---- MODULE AdvImpureInv ----
EXTENDS Naturals, TLC
VARIABLES x, y

Init == x = 0 /\ y = 0

Next ==
    /\ x < 10
    /\ x' = x + 1
    /\ UNCHANGED y

\* Depends on TLCGet("level") (impure!) and only reads y (which NEVER changes!).
\* Slicing MUST NOT skip this invariant — must fail at level 5!
Inv == (y = 0) /\ (TLCGet("level") <= 4)
====
