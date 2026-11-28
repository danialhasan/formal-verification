---- MODULE AdvExceptOutOfDomain ----
EXTENDS Naturals
VARIABLES f, g, step

Init ==
    /\ f = <<10, 20, 30>>
    /\ g = [i \in 2..4 |-> i * 10]
    /\ step = 0

\* Out-of-domain EXCEPT keys (99, 0 on tuple; 1, 5 on 2..4 function) must be no-ops
\* without evaluating the update expression (1 \div 0) or corrupting valid slots.
StepNoopExcept ==
    /\ step = 0
    /\ step' = 1
    /\ f' = [f EXCEPT ![99] = 1 \div 0, ![0] = @ + 1, ![2] = @ + 5]
    /\ g' = [g EXCEPT ![1] = 1 \div 0, ![5] = @ + 1, ![3] = @ + 7]

StepBadApply ==
    /\ step = 1
    /\ step' = 2
    /\ UNCHANGED <<f, g>>

Next == StepNoopExcept \/ StepBadApply

\* At step = 2, out-of-domain function application g[1] must fail with runtime error.
Inv ==
    /\ DOMAIN f = 1..3
    /\ DOMAIN g = 2..4
    /\ (step = 0 => (f[2] = 20 /\ g[3] = 30))
    /\ (step = 1 => (f[2] = 25 /\ g[3] = 37))
    /\ (step < 2 \/ g[1] = 0)
====
