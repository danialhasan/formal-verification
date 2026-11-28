---- MODULE AdvUnchanged36 ----
EXTENDS Naturals
VARIABLES
    v01, v02, v03, v04, v05, v06, v07, v08, v09, v10,
    v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
    v21, v22, v23, v24, v25, v26, v27, v28, v29, v30,
    v31, v32, v33, v34, v35, v36

tail == <<v02, v03, v04, v05, v06, v07, v08, v09, v10,
          v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
          v21, v22, v23, v24, v25, v26, v27, v28, v29, v30,
          v31, v32, v33, v34, v35, v36>>

Init ==
    /\ v01 = 0 /\ v02 = 0 /\ v03 = 0 /\ v04 = 0 /\ v05 = 0 /\ v06 = 0
    /\ v07 = 0 /\ v08 = 0 /\ v09 = 0 /\ v10 = 0 /\ v11 = 0 /\ v12 = 0
    /\ v13 = 0 /\ v14 = 0 /\ v15 = 0 /\ v16 = 0 /\ v17 = 0 /\ v18 = 0
    /\ v19 = 0 /\ v20 = 0 /\ v21 = 0 /\ v22 = 0 /\ v23 = 0 /\ v24 = 0
    /\ v25 = 0 /\ v26 = 0 /\ v27 = 0 /\ v28 = 0 /\ v29 = 0 /\ v30 = 0
    /\ v31 = 0 /\ v32 = 0 /\ v33 = 0 /\ v34 = 0 /\ v35 = 0 /\ v36 = 0

StepA ==
    /\ v01 < 3
    /\ v01' = v01 + 1
    /\ UNCHANGED tail  \* 35 variables (> 32!)

\* Pre-assigned variable + duplicate variable inside 36-var UNCHANGED (forces slow path in UNCHANGED!)
StepB ==
    /\ v01 = 3 /\ v36 < 2
    /\ v36' = v36 + 1
    /\ v01' = 3
    /\ UNCHANGED <<v01, v01, v02, v03, v04, v05, v06, v07, v08, v09, v10,
                   v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
                   v21, v22, v23, v24, v25, v26, v27, v28, v29, v30,
                   v31, v32, v33, v34, v35>>

Next == StepA \/ StepB

TypeOK == v01 \in 0..3 /\ v36 \in 0..2 /\ {v01, v36} \subseteq 0..3
====
