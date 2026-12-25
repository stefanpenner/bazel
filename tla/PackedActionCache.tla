------------------------- MODULE PackedActionCache -------------------------
(* Formal model of PackedActionCache (ac.head, ac.lock, ac-<gen>.dat,        *)
(* ac-<gen>.idx) under concurrent Put, lock-free Get, Compact, and Crash.    *)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS
    RetryOnOpenRace,   \* TRUE: Get retries if Compact unlinks gen mid-open.
    LockCompaction,    \* TRUE: Compact holds ac.lock across copy+swap.
    MaxGen,
    MaxPuts,
    MaxCompacts,
    MaxCrashes

Keys == {"k1", "k2"}
Vals == {"v1", "v2"}
Gens == 1..MaxGen

VARIABLES
    head,          \* 0 if uninitialized, else active generation in ac.head
    lockHolder,    \* "NONE" | "PUT" | "COMPACT"
    linked,        \* SUBSET Gens: generations currently linked in ac_pack/
    dat,           \* [Gens -> Seq([k |-> Key, v |-> Val, valid |-> BOOLEAN])]
    idx,           \* [Gens -> Seq([k |-> Key, off |-> Nat, valid |-> BOOLEAN])]
    oracle,        \* [Keys -> SUBSET Vals]: all values ever written per key
    committed,     \* [Keys -> Vals \union {"NONE"}]: latest committed value
    \* Put process state
    pPhase, pGen, pKey, pVal, pOff, putsDone,
    \* Compactor process state
    cPhase, cOldGen, cNewGen, cSnap, compactsDone,
    \* Lock-free Reader (Get) process state
    rPhase, rKey, rGen, rAttempts, rResult, rErr,
    \* Crash budget
    crashes

vars == <<head, lockHolder, linked, dat, idx, oracle, committed,
          pPhase, pGen, pKey, pVal, pOff, putsDone,
          cPhase, cOldGen, cNewGen, cSnap, compactsDone,
          rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

EmptyDat == [g \in Gens |-> <<>>]
EmptyIdx == [g \in Gens |-> <<>>]

(* Latest valid index entry position in idx[g] for key k, or 0 if absent. *)
LatestIdxPos(idxSeq, k) ==
    LET matches == {i \in 1..Len(idxSeq) : idxSeq[i].valid /\ idxSeq[i].k = k}
    IN IF matches = {} THEN 0 ELSE CHOOSE m \in matches : \A j \in matches : m >= j

(* Read value for key k from (datSeq, idxSeq) with key+CRC check. *)
ReadFromGen(datSeq, idxSeq, k) ==
    LET pos == LatestIdxPos(idxSeq, k)
    IN IF pos = 0 THEN "MISS"
       ELSE LET off == idxSeq[pos].off
            IN IF off >= 1 /\ off <= Len(datSeq) /\ datSeq[off].valid /\ datSeq[off].k = k
               THEN datSeq[off].v
               ELSE "MISS"

Init ==
    /\ head = 0
    /\ lockHolder = "NONE"
    /\ linked = {}
    /\ dat = EmptyDat
    /\ idx = EmptyIdx
    /\ oracle = [k \in Keys |-> {}]
    /\ committed = [k \in Keys |-> "NONE"]
    /\ pPhase = "IDLE" /\ pGen = 0 /\ pKey = "k1" /\ pVal = "v1" /\ pOff = 0 /\ putsDone = 0
    /\ cPhase = "IDLE" /\ cOldGen = 0 /\ cNewGen = 0 /\ cSnap = [k \in Keys |-> "MISS"] /\ compactsDone = 0
    /\ rPhase = "IDLE" /\ rKey = "k1" /\ rGen = 0 /\ rAttempts = 0 /\ rResult = "NONE" /\ rErr = FALSE
    /\ crashes = 0

(* ---- Writer (Put) ---- *)
PutAcquire(k, v) ==
    /\ pPhase = "IDLE" /\ putsDone < MaxPuts
    /\ lockHolder = "NONE"
    /\ lockHolder' = "PUT"
    /\ IF head = 0 THEN
          /\ head' = 1
          /\ linked' = linked \union {1}
          /\ pGen' = 1
       ELSE
          /\ head' = head
          /\ linked' = linked
          /\ pGen' = head
    /\ pPhase' = "LOCKED"
    /\ pKey' = k /\ pVal' = v /\ pOff' = 0
    /\ oracle' = [oracle EXCEPT ![k] = @ \union {v}]
    /\ UNCHANGED <<dat, idx, committed, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

PutWriteDat ==
    /\ pPhase = "LOCKED"
    /\ dat' = [dat EXCEPT ![pGen] = Append(@, [k |-> pKey, v |-> pVal, valid |-> TRUE])]
    /\ pOff' = Len(dat[pGen]) + 1
    /\ pPhase' = "WROTE_DAT"
    /\ UNCHANGED <<head, lockHolder, linked, idx, oracle, committed,
                   pGen, pKey, pVal, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

PutWriteIdx ==
    /\ pPhase = "WROTE_DAT"
    /\ idx' = [idx EXCEPT ![pGen] = Append(@, [k |-> pKey, off |-> pOff, valid |-> TRUE])]
    /\ committed' = [committed EXCEPT ![pKey] = pVal]
    /\ lockHolder' = "NONE"
    /\ pPhase' = "IDLE"
    /\ putsDone' = putsDone + 1
    /\ UNCHANGED <<head, linked, dat, oracle, pGen, pKey, pVal, pOff,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

(* Crash between dat append and idx append: unindexed tail remains, OS drops ac.lock. *)
PutCrashAfterDat ==
    /\ pPhase = "WROTE_DAT" /\ crashes < MaxCrashes
    /\ lockHolder' = "NONE"
    /\ pPhase' = "IDLE"
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<head, linked, dat, idx, oracle, committed,
                   pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr>>

(* ---- Compactor (Compact) ---- *)
CompactStart ==
    /\ cPhase = "IDLE" /\ compactsDone < MaxCompacts
    /\ head > 0 /\ head < MaxGen
    /\ (LockCompaction => lockHolder = "NONE")
    /\ lockHolder' = IF LockCompaction THEN "COMPACT" ELSE lockHolder
    /\ cOldGen' = head
    /\ cNewGen' = head + 1
    /\ cSnap' = [k \in Keys |-> ReadFromGen(dat[head], idx[head], k)]
    /\ cPhase' = "COPIED_SNAP"
    /\ UNCHANGED <<head, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

CompactWriteNew ==
    /\ cPhase = "COPIED_SNAP"
    /\ LET v1 == cSnap["k1"]
           v2 == cSnap["k2"]
           d1 == IF v1 /= "MISS" THEN <<[k |-> "k1", v |-> v1, valid |-> TRUE]>> ELSE <<>>
           i1 == IF v1 /= "MISS" THEN <<[k |-> "k1", off |-> 1, valid |-> TRUE]>> ELSE <<>>
           d2 == IF v2 /= "MISS" THEN Append(d1, [k |-> "k2", v |-> v2, valid |-> TRUE]) ELSE d1
           i2 == IF v2 /= "MISS" THEN Append(i1, [k |-> "k2", off |-> Len(d1) + 1, valid |-> TRUE]) ELSE i1
       IN /\ dat' = [dat EXCEPT ![cNewGen] = d2]
          /\ idx' = [idx EXCEPT ![cNewGen] = i2]
    /\ linked' = linked \union {cNewGen}
    /\ cPhase' = "WROTE_NEW"
    /\ UNCHANGED <<head, lockHolder, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

CompactSwapHead ==
    /\ cPhase = "WROTE_NEW"
    /\ head' = cNewGen
    /\ cPhase' = "SWAPPED"
    /\ UNCHANGED <<lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

CompactUnlinkOld ==
    /\ cPhase = "SWAPPED"
    /\ linked' = linked \ {cOldGen}
    /\ lockHolder' = IF LockCompaction THEN "NONE" ELSE lockHolder
    /\ cPhase' = "IDLE"
    /\ compactsDone' = compactsDone + 1
    /\ UNCHANGED <<head, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cOldGen, cNewGen, cSnap,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr, crashes>>

(* Crash before ac.head swap: stale cNewGen files remain on disk, head unchanged. *)
CompactCrashBeforeSwap ==
    /\ cPhase = "WROTE_NEW" /\ crashes < MaxCrashes
    /\ lockHolder' = IF LockCompaction THEN "NONE" ELSE lockHolder
    /\ cPhase' = "IDLE"
    /\ crashes' = crashes + 1
    /\ UNCHANGED <<head, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cOldGen, cNewGen, cSnap, compactsDone,
                   rPhase, rKey, rGen, rAttempts, rResult, rErr>>

(* ---- Lock-free Reader (Get) ---- *)
GetStart(k) ==
    /\ rPhase = "IDLE"
    /\ rPhase' = "READ_HEAD"
    /\ rKey' = k /\ rGen' = 0 /\ rAttempts' = 0 /\ rResult' = "NONE"
    /\ UNCHANGED <<head, lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone, rErr, crashes>>

GetReadHead ==
    /\ rPhase = "READ_HEAD"
    /\ IF head = 0 THEN
          /\ rResult' = "MISS"
          /\ rPhase' = "IDLE"
          /\ rGen' = 0
       ELSE
          /\ rGen' = head
          /\ rPhase' = "OPEN_DAT"
          /\ rResult' = "NONE"
    /\ UNCHANGED <<head, lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rKey, rAttempts, rErr, crashes>>

GetOpenDat ==
    /\ rPhase = "OPEN_DAT"
    /\ IF rGen \in linked THEN
          /\ rPhase' = "OPEN_IDX"
          /\ rAttempts' = rAttempts
          /\ rErr' = rErr
       ELSE IF RetryOnOpenRace /\ rAttempts < 3 THEN
          /\ rPhase' = "READ_HEAD"
          /\ rAttempts' = rAttempts + 1
          /\ rErr' = rErr
       ELSE
          /\ rPhase' = "IDLE"
          /\ rAttempts' = rAttempts
          /\ rErr' = TRUE
    /\ UNCHANGED <<head, lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rKey, rGen, rResult, crashes>>

GetOpenIdx ==
    /\ rPhase = "OPEN_IDX"
    /\ IF rGen \in linked THEN
          /\ rPhase' = "READING"
          /\ rAttempts' = rAttempts
          /\ rErr' = rErr
       ELSE IF RetryOnOpenRace /\ rAttempts < 3 THEN
          /\ rPhase' = "READ_HEAD"
          /\ rAttempts' = rAttempts + 1
          /\ rErr' = rErr
       ELSE
          /\ rPhase' = "IDLE"
          /\ rAttempts' = rAttempts
          /\ rErr' = TRUE
    /\ UNCHANGED <<head, lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rKey, rGen, rResult, crashes>>

(* Once both fds are open on POSIX, pread succeeds even if Compact unlinks rGen. *)
GetFinish ==
    /\ rPhase = "READING"
    /\ rResult' = ReadFromGen(dat[rGen], idx[rGen], rKey)
    /\ rPhase' = "IDLE"
    /\ UNCHANGED <<head, lockHolder, linked, dat, idx, oracle, committed,
                   pPhase, pGen, pKey, pVal, pOff, putsDone,
                   cPhase, cOldGen, cNewGen, cSnap, compactsDone,
                   rKey, rGen, rAttempts, rErr, crashes>>

Next ==
    \/ \E k \in Keys, v \in Vals : PutAcquire(k, v)
    \/ PutWriteDat
    \/ PutWriteIdx
    \/ PutCrashAfterDat
    \/ CompactStart
    \/ CompactWriteNew
    \/ CompactSwapHead
    \/ CompactUnlinkOld
    \/ CompactCrashBeforeSwap
    \/ \E k \in Keys : GetStart(k)
    \/ GetReadHead
    \/ GetOpenDat
    \/ GetOpenIdx
    \/ GetFinish

Spec == Init /\ [][Next]_vars

(* ---- Safety Invariants ---- *)
NoReaderError == ~rErr

NoCorruptRead ==
    rResult \notin {"NONE", "MISS"} => rResult \in oracle[rKey]

NoLostCommittedWrite ==
    (pPhase = "IDLE" /\ cPhase = "IDLE" /\ head > 0) =>
        \A k \in Keys :
            committed[k] /= "NONE" => ReadFromGen(dat[head], idx[head], k) = committed[k]

HeadAlwaysLinked ==
    head > 0 => head \in linked
=============================================================================
