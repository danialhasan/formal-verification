---- MODULE AdvRecursiveMemo ----
EXTENDS Naturals

VARIABLE x

RECURSIVE ReadA(_), ReadB(_)
ReadA(n) == IF n = 0 THEN x ELSE ReadB(n - 1)
ReadB(n) == ReadA(n)

Init == x = 0
Next == x < 2 /\ x' = x + 1

\* The first call enters the analysis of the recursive cycle through ReadA.
\* ReadB(0) must track x across successor states despite its literal argument.
Inv == /\ ReadA(0) = x
       /\ ReadB(0) = x

====
