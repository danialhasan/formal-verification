---- MODULE AdvPackedLiveFairness ----
EXTENDS Integers

VARIABLE pc, turn

vars == <<pc, turn>>

TypeOK == pc \in 0..3 /\ turn \in 0..1

Init == pc = 0 /\ turn = 0

To1 == pc = 0 /\ pc' = 1 /\ turn' = 1 - turn
To0 == pc = 1 /\ pc' = 0 /\ turn' = turn
To2 == pc = 1 /\ turn = 1 /\ pc' = 2 /\ turn' = turn
Overshoot == pc = 2 /\ pc' = 3 /\ turn' = turn
Stay == pc = 2 /\ UNCHANGED vars

Next == To1 \/ To0 \/ To2 \/ Overshoot \/ Stay

Cons == pc <= 2

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ WF_vars(To1)
    /\ WF_vars(To0)
    /\ WF_vars(pc = 0 /\ UNCHANGED vars)
    /\ SF_vars(To2)

Inv == pc <= 3

Prop ==
    /\ (pc = 0 ~> pc = 2)
    /\ <>[](pc = 2)
====
