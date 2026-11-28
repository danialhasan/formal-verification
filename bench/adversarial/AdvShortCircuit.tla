---- MODULE AdvShortCircuit ----
EXTENDS Integers
VARIABLES x, y

Init == x = 1 /\ y = 1

Next ==
    \/ (x = 1 /\ y = 1 /\ x' = 0 /\ y' = 0)  \* BOTH change: y > 0 must short-circuit FALSE (invariant violation, NOT div-by-zero error!)
    \/ (x = 0 /\ y = 0 /\ UNCHANGED <<x, y>>)

Inv == (y > 0) /\ ((1 \div x) > 0)
====
