---- MODULE AdvLivenessFairness ----
EXTENDS Naturals
VARIABLES phase, retries

vars == <<phase, retries>>

Init == phase = "start" /\ retries = 0

Retry ==
    /\ phase = "start"
    /\ retries < 2
    /\ retries' = retries + 1
    /\ UNCHANGED phase

Complete ==
    /\ phase = "start"
    /\ retries = 2
    /\ phase' = "done"
    /\ UNCHANGED retries

Stall ==
    /\ phase = "start"
    /\ UNCHANGED vars

Next == Retry \/ Complete \/ Stall

\* Missing WF_vars(Retry)! So even with WF_vars(Complete), system can stall at retries = 0 forever!
\* Compiled EnabledAngle MUST still detect the liveness counterexample!
Spec == Init /\ [][Next]_vars /\ WF_vars(Complete)

EventuallyDone == <>(phase = "done")
====
