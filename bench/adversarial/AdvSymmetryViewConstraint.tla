---- MODULE AdvSymmetryViewConstraint ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES state, tag

Perms == Permutations(Nodes)
View == state
Cons == tag <= 1

Init ==
    /\ state = [n \in Nodes |-> 0]
    /\ tag = 0

BumpTag ==
    /\ tag = 0
    /\ tag' = 1
    /\ UNCHANGED state

BumpNode(n) ==
    /\ state[n] < 2
    /\ state' = [state EXCEPT ![n] = @ + 1]
    /\ tag' = IF tag < 2 THEN tag + 1 ELSE tag

Next == BumpTag \/ (\E n \in Nodes : BumpNode(n))

\* Combines SYMMETRY + VIEW + CONSTRAINT on a finite-domain function [Nodes -> 0..2].
\* VIEW drops tag, SYMMETRY collapses permutations of Nodes, and CONSTRAINT rejects tag = 2,
\* yet TLC still evaluates Inv on the constraint-rejected state and detects the violation.
Inv ==
    /\ state \in [Nodes -> 0..2]
    /\ ~(tag = 2 /\ (\E n \in Nodes : state[n] = 2))
====
