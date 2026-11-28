---- MODULE AdvConstraintInv ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\ y = 0

Next ==
    /\ x < 5
    /\ x' = x + 1
    /\ y' = IF x = 3 THEN 99 ELSE y

\* Rejects x > 3, so the state (x=4, y=99) is NOT added to states,
\* YET TLC still evaluates Inv on it and MUST report violation!
Cons == x <= 3
Inv == y < 50
====
