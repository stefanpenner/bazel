-------------------------- MODULE SkycacheOutputs --------------------------
(* A build that retrieves cached action values reports success only if each  *)
(* requested output is on disk with the bytes that the source produces.      *)
(* This module adds the disk to the contract of SkycacheV2, which models     *)
(* values only. A cached value holds the digest of the output, not its bytes. *)
EXTENDS Naturals

CONSTANTS
    ValidateHit,       \* A hit must match the disk, or it becomes a miss.
    CheckCompletion,   \* A build stats each requested output before success.
    MaxBuilds,
    MaxDamage,
    MaxRogue           \* Actions that delete an output of another action.

Outputs == {"dep", "top"}
Sources == {"v1", "v2"}
Absent  == "absent"

(* "top" reads "dep", so both have the bytes of the source. *)
Expected(src) == src

VARIABLES source, disk, store, phase, done, rc, builds, damage, rogue
vars == <<source, disk, store, phase, done, rc, builds, damage, rogue>>

Init ==
    /\ source = "v1"
    /\ disk = [o \in Outputs |-> Expected("v1")]
    /\ store = {"v1"}                       \* Sources with a primed baseline.
    /\ phase = "IDLE" /\ done = {} /\ rc = "NONE"
    /\ builds = 0 /\ damage = 0 /\ rogue = 0

(* A user edits or reverts the source, and does not touch the outputs. *)
EditSource(s) ==
    /\ phase = "IDLE" /\ s /= source
    /\ source' = s /\ rc' = "NONE"
    /\ UNCHANGED <<disk, store, phase, done, builds, damage, rogue>>

DamageOutput(o, bytes) ==
    /\ phase = "IDLE" /\ damage < MaxDamage /\ disk[o] /= bytes
    /\ disk' = [disk EXCEPT ![o] = bytes]
    /\ damage' = damage + 1 /\ rc' = "NONE"
    /\ UNCHANGED <<source, store, phase, done, builds, rogue>>

StartBuild ==
    /\ phase = "IDLE" /\ builds < MaxBuilds
    /\ phase' = "BUILDING" /\ done' = {} /\ rc' = "NONE" /\ builds' = builds + 1
    /\ UNCHANGED <<source, disk, store, damage, rogue>>

IsHit(o) ==
    /\ source \in store
    /\ ValidateHit => disk[o] = Expected(source)

Hit(o) ==
    /\ phase = "BUILDING" /\ o \notin done /\ IsHit(o)
    /\ done' = done \union {o}
    /\ UNCHANGED <<source, disk, store, phase, rc, builds, damage, rogue>>

(* The action of "top" reads the bytes of "dep", so "dep" is done first. *)
Execute(o) ==
    /\ phase = "BUILDING" /\ o \notin done /\ ~IsHit(o)
    /\ o = "top" => "dep" \in done
    /\ disk' = [disk EXCEPT ![o] = IF o = "top" THEN disk["dep"] ELSE Expected(source)]
    /\ done' = done \union {o}
    /\ UNCHANGED <<source, store, phase, rc, builds, damage, rogue>>

RogueDelete(o) ==
    /\ phase = "BUILDING" /\ done = Outputs /\ rogue < MaxRogue
    /\ disk' = [disk EXCEPT ![o] = Absent]
    /\ rogue' = rogue + 1
    /\ UNCHANGED <<source, store, phase, done, rc, builds, damage>>

Complete ==
    /\ phase = "BUILDING" /\ done = Outputs
    /\ rc' = IF CheckCompletion /\ \E o \in Outputs : disk[o] = Absent
             THEN "FAILED" ELSE "OK"
    /\ phase' = "IDLE"
    /\ UNCHANGED <<source, disk, store, done, builds, damage, rogue>>

Next ==
    \/ \E s \in Sources : EditSource(s)
    \/ \E o \in Outputs, b \in Sources \union {Absent} : DamageOutput(o, b)
    \/ StartBuild
    \/ \E o \in Outputs : Hit(o) \/ Execute(o) \/ RogueDelete(o)
    \/ Complete

Spec == Init /\ [][Next]_vars /\ WF_vars(\E o \in Outputs : Hit(o) \/ Execute(o))
             /\ WF_vars(Complete)

SuccessMeansCorrectOutputs ==
    rc = "OK" => \A o \in Outputs : disk[o] = Expected(source)

(* The gate must not turn an intact output into a miss. *)
IntactOutputsHit ==
    (source \in store /\ \A o \in Outputs : disk[o] = Expected(source))
        => \A o \in Outputs : IsHit(o)

BuildsFinish == (phase = "BUILDING") ~> (phase = "IDLE")
=============================================================================
