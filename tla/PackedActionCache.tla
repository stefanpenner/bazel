------------------------- MODULE PackedActionCache -------------------------
(* Collapsed, high-fidelity formal model of PackedActionCache covering:      *)
(*   - Concurrent Put (dat-then-idx append, torn idx tail + repair truncate) *)
(*   - Concurrent TryTouch (recheck latest offset under ac.lock)             *)
(*   - Legacy ac/ promotion (putIfAbsent under ac.lock)                      *)
(*   - Lock-free Get with cached generation/index & open-race retry          *)
(*   - Compaction (ac.lock, maxGen+1, atomic ac.head swap, split unlink)     *)
(*   - Crashes after dat append, torn idx append, before/after head swap     *)
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    Keys,              \* Model-value symmetry set, e.g. {k1, k2}
    RetryOnOpenRace,   \* TRUE: Get retries if Compact unlinks gen mid-open
    LockCompaction,    \* TRUE: Compact holds ac.lock across copy+swap+unlink
    TouchRecheck,      \* TRUE: TryTouch verifies latest offset under ac.lock
    RepairTornIdx,     \* TRUE: Put truncates torn .idx tail before appending
    PromoteIfAbsent,   \* TRUE: legacy promotion uses putIfAbsent
    MaxGen,
    MaxVer,
    MaxCrashes

Gens == 1..MaxGen
Null == "NONE"

VARIABLES
    head,          \* 0 if uninitialized, else active generation in ac.head
    lockHolder,    \* "NONE" | "PUT" | "COMPACT" | "TOUCH" | "PROMOTE"
    datLinked,     \* SUBSET Gens: ac-<g>.dat exists in directory
    idxLinked,     \* SUBSET Gens: ac-<g>.idx exists in directory
    tornIdx,       \* [Gens -> BOOLEAN]: unaligned partial tail at end of idx[g]
    idxPoisoned,   \* [Gens -> BOOLEAN]: write appended after unaligned torn tail
    idxMap,        \* [Gens -> [Keys -> 0..MaxVer]]: latest indexed ver per key
    datMaxVer,     \* [Gens -> [Keys -> 0..MaxVer]]: latest dat ver per key
    committed,     \* [Keys -> 0..MaxVer]: latest committed version
    nextVer,       \* [Keys -> 1..(MaxVer+1)]: next monotonic version per key
    maxEverGen,    \* highest generation ever created (prevents orphan reuse)
    \* Writer (Put) — canonicalized to 0/Null when IDLE
    pPhase, pGen, pKey, pVer,
    \* TryTouch — canonicalized when IDLE
    tPhase, tGen, tKey, tVer,
    \* Legacy promotion — canonicalized when IDLE
    mPhase, mKey, mVer,
    \* Compactor — canonicalized when IDLE
    cPhase, cOldGen, cNewGen,
    \* Lock-free Reader (Get) — canonicalized when IDLE
    rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
    \* Fault counter
    crashes

vars == <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
          idxMap, datMaxVer, committed, nextVer, maxEverGen,
          pPhase, pGen, pKey, pVer,
          tPhase, tGen, tKey, tVer,
          mPhase, mKey, mVer,
          cPhase, cOldGen, cNewGen,
          rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
          crashes>>

ZeroKeyMap == [k \in Keys |-> 0]
FalseGenMap == [g \in Gens |-> FALSE]

(* Clear unreferenced, unlinked generations to collapse state space. *)
GcGenMaps(dLink, iLink, h, rOpen, dMap, iMap, tMap, pMap) ==
    LET keep == dLink \union iLink \union {h, rOpen}
    IN [
        d |-> [g \in Gens |-> IF g \in keep THEN dMap[g] ELSE ZeroKeyMap],
        i |-> [g \in Gens |-> IF g \in keep THEN iMap[g] ELSE ZeroKeyMap],
        t |-> [g \in Gens |-> IF g \in keep THEN tMap[g] ELSE FALSE],
        p |-> [g \in Gens |-> IF g \in keep THEN pMap[g] ELSE FALSE]
    ]

Init ==
    /\ head = 0
    /\ lockHolder = Null
    /\ datLinked = {}
    /\ idxLinked = {}
    /\ tornIdx = FalseGenMap
    /\ idxPoisoned = FalseGenMap
    /\ idxMap = [g \in Gens |-> ZeroKeyMap]
    /\ datMaxVer = [g \in Gens |-> ZeroKeyMap]
    /\ committed = ZeroKeyMap
    /\ nextVer = [k \in Keys |-> 1]
    /\ maxEverGen = 0
    /\ pPhase = "IDLE" /\ pGen = 0 /\ pKey = Null /\ pVer = 0
    /\ tPhase = "IDLE" /\ tGen = 0 /\ tKey = Null /\ tVer = 0
    /\ mPhase = "IDLE" /\ mKey = Null /\ mVer = 0
    /\ cPhase = "IDLE" /\ cOldGen = 0 /\ cNewGen = 0
    /\ rPhase = "IDLE" /\ rKey = Null /\ rGen = 0 /\ rOpenGen = 0
    /\ rStartMinVer = 0 /\ rAttempts = 0 /\ rErr = FALSE /\ rBadRead = FALSE
    /\ crashes = 0

(* ---- Writer (Put): acquire ac.lock + append dat[g] ---- *)
PutStart(k) ==
    /\ pPhase = "IDLE" /\ nextVer[k] <= MaxVer
    /\ lockHolder = Null
    /\ LET g == IF head = 0 THEN maxEverGen + 1 ELSE head
       IN /\ g <= MaxGen
          /\ lockHolder' = "PUT"
          /\ IF head = 0 THEN
                /\ head' = g
                /\ maxEverGen' = g
                /\ datLinked' = datLinked \union {g}
                /\ idxLinked' = idxLinked \union {g}
             ELSE
                /\ head' = head
                /\ maxEverGen' = maxEverGen
                /\ datLinked' = datLinked
                /\ idxLinked' = idxLinked
          /\ pGen' = g
          /\ pKey' = k
          /\ pVer' = nextVer[k]
          /\ nextVer' = [nextVer EXCEPT ![k] = @ + 1]
          /\ datMaxVer' = [datMaxVer EXCEPT ![g][k] = nextVer[k]]
          /\ pPhase' = "WROTE_DAT"
    /\ UNCHANGED <<tornIdx, idxPoisoned, idxMap, committed,
                   tPhase, tGen, tKey, tVer, mPhase, mKey, mVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

(* Complete Put: repair torn idx tail (if RepairTornIdx) and append idx[g]. *)
PutCommitIdx ==
    /\ pPhase = "WROTE_DAT"
    /\ IF tornIdx[pGen] /\ ~RepairTornIdx THEN
          /\ idxPoisoned' = [idxPoisoned EXCEPT ![pGen] = TRUE]
          /\ tornIdx' = tornIdx
          /\ idxMap' = idxMap
       ELSE
          /\ idxPoisoned' = idxPoisoned
          /\ tornIdx' = [tornIdx EXCEPT ![pGen] = FALSE]
          /\ idxMap' = [idxMap EXCEPT ![pGen][pKey] = pVer]
    /\ committed' = [committed EXCEPT ![pKey] = pVer]
    /\ lockHolder' = Null
    /\ pPhase' = "IDLE" /\ pGen' = 0 /\ pKey' = Null /\ pVer' = 0
    /\ UNCHANGED <<head, datLinked, idxLinked, datMaxVer, nextVer, maxEverGen,
                   tPhase, tGen, tKey, tVer, mPhase, mKey, mVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

(* Crash during idx write: leaves unaligned torn tail, OS releases ac.lock. *)
PutCrashTornIdx ==
    /\ pPhase = "WROTE_DAT" /\ crashes < MaxCrashes
    /\ tornIdx' = [tornIdx EXCEPT ![pGen] = TRUE]
    /\ lockHolder' = Null
    /\ pPhase' = "IDLE" /\ pGen' = 0 /\ pKey' = Null /\ pVer' = 0
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<head, datLinked, idxLinked, idxPoisoned, idxMap, datMaxVer,
                   committed, nextVer, maxEverGen,
                   tPhase, tGen, tKey, tVer, mPhase, mKey, mVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead>>

(* ---- TryTouch: captures (gen, key, ver) from a read, later tries to touch ---- *)
TouchCapture(k) ==
    /\ tPhase = "IDLE" /\ head > 0 /\ idxMap[head][k] > 0
    /\ tPhase' = "PENDING"
    /\ tGen' = head /\ tKey' = k /\ tVer' = idxMap[head][k]
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, mPhase, mKey, mVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

TouchCommit ==
    /\ tPhase = "PENDING" /\ lockHolder = Null
    /\ IF head = tGen /\ (~TouchRecheck \/ idxMap[tGen][tKey] = tVer) THEN
          /\ IF tornIdx[tGen] /\ ~RepairTornIdx THEN
                /\ idxPoisoned' = [idxPoisoned EXCEPT ![tGen] = TRUE]
                /\ tornIdx' = tornIdx
                /\ idxMap' = idxMap
             ELSE
                /\ idxPoisoned' = idxPoisoned
                /\ tornIdx' = [tornIdx EXCEPT ![tGen] = FALSE]
                /\ idxMap' = [idxMap EXCEPT ![tGen][tKey] = tVer]
       ELSE
          /\ idxPoisoned' = idxPoisoned
          /\ tornIdx' = tornIdx
          /\ idxMap' = idxMap
    /\ tPhase' = "IDLE" /\ tGen' = 0 /\ tKey' = Null /\ tVer' = 0
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, datMaxVer,
                   committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, mPhase, mKey, mVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

(* ---- Legacy ac/ promotion: reads old v=1 while key absent, then promotes ---- *)
PromoteStart(k) ==
    /\ mPhase = "IDLE" /\ head > 0 /\ idxMap[head][k] = 0 /\ nextVer[k] = 1
    /\ mPhase' = "PENDING" /\ mKey' = k /\ mVer' = 1
    /\ nextVer' = [nextVer EXCEPT ![k] = 2]
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

PromoteCommit ==
    /\ mPhase = "PENDING" /\ lockHolder = Null /\ head > 0
    /\ IF ~PromoteIfAbsent \/ idxMap[head][mKey] = 0 THEN
          /\ IF tornIdx[head] /\ ~RepairTornIdx THEN
                /\ idxPoisoned' = [idxPoisoned EXCEPT ![head] = TRUE]
                /\ tornIdx' = tornIdx
                /\ idxMap' = idxMap
                /\ datMaxVer' = datMaxVer
             ELSE
                /\ idxPoisoned' = idxPoisoned
                /\ tornIdx' = [tornIdx EXCEPT ![head] = FALSE]
                /\ idxMap' = [idxMap EXCEPT ![head][mKey] = mVer]
                /\ datMaxVer' = [datMaxVer EXCEPT ![head][mKey] = IF mVer > @ THEN mVer ELSE @]
          /\ committed' = [committed EXCEPT ![mKey] = IF @ = 0 THEN mVer ELSE @]
       ELSE
          /\ idxPoisoned' = idxPoisoned /\ tornIdx' = tornIdx
          /\ idxMap' = idxMap /\ datMaxVer' = datMaxVer /\ committed' = committed
    /\ mPhase' = "IDLE" /\ mKey' = Null /\ mVer' = 0
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   cPhase, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

(* ---- Compactor: copy live entries into maxEverGen+1, swap head, split unlink ---- *)
CompactCopyNew ==
    /\ cPhase = "IDLE" /\ head > 0 /\ maxEverGen < MaxGen
    /\ (LockCompaction => lockHolder = Null)
    /\ LET newG == maxEverGen + 1
       IN /\ lockHolder' = IF LockCompaction THEN "COMPACT" ELSE lockHolder
          /\ cOldGen' = head
          /\ cNewGen' = newG
          /\ maxEverGen' = newG
          /\ datMaxVer' = [datMaxVer EXCEPT ![newG] = idxMap[head]]
          /\ idxMap' = [idxMap EXCEPT ![newG] = idxMap[head]]
          /\ tornIdx' = [tornIdx EXCEPT ![newG] = FALSE]
          /\ idxPoisoned' = [idxPoisoned EXCEPT ![newG] = FALSE]
          /\ datLinked' = datLinked \union {newG}
          /\ idxLinked' = idxLinked \union {newG}
          /\ cPhase' = "WROTE_NEW"
    /\ UNCHANGED <<head, committed, nextVer,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

CompactSwapHead ==
    /\ cPhase = "WROTE_NEW"
    /\ head' = cNewGen
    /\ cPhase' = "SWAPPED"
    /\ UNCHANGED <<lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

(* Split unlink: unlink dat first, then idx (models 2-step sweepOrphanGenerations). *)
CompactUnlinkDat ==
    /\ cPhase = "SWAPPED"
    /\ datLinked' = datLinked \ {cOldGen}
    /\ cPhase' = "UNLINKED_DAT"
    /\ UNCHANGED <<head, lockHolder, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cOldGen, cNewGen,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

CompactUnlinkIdx ==
    /\ cPhase = "UNLINKED_DAT"
    /\ LET newIdxLinked == idxLinked \ {cOldGen}
           gc == GcGenMaps(datLinked, newIdxLinked, head, rOpenGen, datMaxVer, idxMap, tornIdx, idxPoisoned)
       IN /\ idxLinked' = newIdxLinked
          /\ datMaxVer' = gc.d /\ idxMap' = gc.i /\ tornIdx' = gc.t /\ idxPoisoned' = gc.p
    /\ lockHolder' = IF LockCompaction THEN Null ELSE lockHolder
    /\ cPhase' = "IDLE" /\ cOldGen' = 0 /\ cNewGen' = 0
    /\ UNCHANGED <<head, datLinked, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead,
                   crashes>>

CompactCrashBeforeSwap ==
    /\ cPhase = "WROTE_NEW" /\ crashes < MaxCrashes
    /\ lockHolder' = IF LockCompaction THEN Null ELSE lockHolder
    /\ cPhase' = "IDLE" /\ cOldGen' = 0 /\ cNewGen' = 0
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<head, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer,
                   rPhase, rKey, rGen, rOpenGen, rStartMinVer, rAttempts, rErr, rBadRead>>

(* ---- Lock-free Reader (Get): read head, open dat, open idx, pread + verify ---- *)
GetStart(k) ==
    /\ rPhase = "IDLE" /\ head > 0
    /\ rPhase' = "OPEN_DAT"
    /\ rKey' = k
    /\ rGen' = head
    /\ rOpenGen' = 0
    /\ rStartMinVer' = committed[k]
    /\ rAttempts' = 0
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cPhase, cOldGen, cNewGen, rErr, rBadRead, crashes>>

GetOpenDat ==
    /\ rPhase = "OPEN_DAT"
    /\ IF rGen \in datLinked THEN
          /\ rPhase' = "OPEN_IDX"
          /\ rOpenGen' = rGen
          /\ rGen' = rGen /\ rAttempts' = rAttempts /\ rErr' = rErr
          /\ rKey' = rKey /\ rStartMinVer' = rStartMinVer
       ELSE IF RetryOnOpenRace /\ rAttempts < 3 THEN
          /\ rPhase' = "OPEN_DAT"
          /\ rGen' = head /\ rOpenGen' = 0
          /\ rAttempts' = rAttempts + 1 /\ rErr' = rErr
          /\ rKey' = rKey /\ rStartMinVer' = rStartMinVer
       ELSE
          /\ rPhase' = "IDLE" /\ rKey' = Null /\ rGen' = 0 /\ rOpenGen' = 0
          /\ rStartMinVer' = 0 /\ rAttempts' = 0 /\ rErr' = TRUE
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cPhase, cOldGen, cNewGen, rBadRead, crashes>>

GetOpenIdx ==
    /\ rPhase = "OPEN_IDX"
    /\ IF rGen \in idxLinked THEN
          /\ rPhase' = "READING"
          /\ rGen' = rGen /\ rOpenGen' = rOpenGen /\ rAttempts' = rAttempts /\ rErr' = rErr
          /\ rKey' = rKey /\ rStartMinVer' = rStartMinVer
       ELSE IF RetryOnOpenRace /\ rAttempts < 3 THEN
          /\ rPhase' = "OPEN_DAT"
          /\ rGen' = head /\ rOpenGen' = 0
          /\ rAttempts' = rAttempts + 1 /\ rErr' = rErr
          /\ rKey' = rKey /\ rStartMinVer' = rStartMinVer
       ELSE
          /\ rPhase' = "IDLE" /\ rKey' = Null /\ rGen' = 0 /\ rOpenGen' = 0
          /\ rStartMinVer' = 0 /\ rAttempts' = 0 /\ rErr' = TRUE
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, tornIdx, idxPoisoned,
                   idxMap, datMaxVer, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cPhase, cOldGen, cNewGen, rBadRead, crashes>>

GetFinish ==
    /\ rPhase = "READING"
    /\ LET v == idxMap[rOpenGen][rKey]
           \* LinearizableRead: every non-evicted committed write before GetStart must be visible!
           staleOrMissing == (rStartMinVer > 0) /\ (v < rStartMinVer)
           gc == GcGenMaps(datLinked, idxLinked, head, 0, datMaxVer, idxMap, tornIdx, idxPoisoned)
       IN /\ rBadRead' = (rBadRead \/ staleOrMissing \/ (v > datMaxVer[rOpenGen][rKey]))
          /\ datMaxVer' = gc.d /\ idxMap' = gc.i /\ tornIdx' = gc.t /\ idxPoisoned' = gc.p
    /\ rPhase' = "IDLE" /\ rKey' = Null /\ rGen' = 0 /\ rOpenGen' = 0
    /\ rStartMinVer' = 0 /\ rAttempts' = 0
    /\ UNCHANGED <<head, lockHolder, datLinked, idxLinked, committed, nextVer, maxEverGen,
                   pPhase, pGen, pKey, pVer, tPhase, tGen, tKey, tVer,
                   mPhase, mKey, mVer, cPhase, cOldGen, cNewGen, rErr, crashes>>

Next ==
    \/ \E k \in Keys : PutStart(k)
    \/ PutCommitIdx
    \/ PutCrashTornIdx
    \/ \E k \in Keys : TouchCapture(k)
    \/ TouchCommit
    \/ \E k \in Keys : PromoteStart(k)
    \/ PromoteCommit
    \/ CompactCopyNew
    \/ CompactSwapHead
    \/ CompactUnlinkDat
    \/ CompactUnlinkIdx
    \/ CompactCrashBeforeSwap
    \/ \E k \in Keys : GetStart(k)
    \/ GetOpenDat
    \/ GetOpenIdx
    \/ GetFinish

Spec == Init /\ [][Next]_vars

KeySym == Permutations(Keys)

(* ---- Safety Invariants ---- *)
NoReaderError == ~rErr

LinearizableRead == ~rBadRead

NoIndexPoisoning == \A g \in Gens : ~idxPoisoned[g]

(* Holds in ALL phases, not only IDLE! *)
NoLostCommittedWrite ==
    head > 0 =>
        \A k \in Keys :
            committed[k] > 0 => idxMap[head][k] = committed[k]

HeadAlwaysLinked ==
    head > 0 => (head \in datLinked /\ head \in idxLinked)
=============================================================================
