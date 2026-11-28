---- MODULE AdvSubsetIdentity ----
EXTENDS Naturals

VARIABLE x

Init == x = 0
Next == x = 0 /\ x' = 1

\* Even when both operands name the same lazy set, TLC enumerates it
\* for the subset comparison and reports division by zero at x = 1.
Bad == {p \in (1..1) \X (1..1) : 1 \div 0 = 0}
Inv == x = 0 \/ Bad \subseteq Bad

====
