---- MODULE AdvDynTypeChange ----
EXTENDS Naturals, Sequences
VARIABLES step, payload, fn

\* Starts with pure small integers and [1..2 -> {0}], then changes variable types
\* across transitions (Int -> Str -> Record -> Tuple -> wide Int, and [1..2 -> Int] -> Record of sets).
\* Catches unsound static type / domain inference without TypeOK.
Init ==
    /\ step = 0
    /\ payload = 0
    /\ fn = [i \in 1..2 |-> 0]

Step1 ==
    /\ step = 0
    /\ step' = 1
    /\ payload' = 1
    /\ fn' = [fn EXCEPT ![1] = 2]

Step2 ==
    /\ step = 1
    /\ step' = 2
    /\ payload' = "str"
    /\ fn' = [i \in {"a", "b"} |-> IF i = "a" THEN 1 ELSE {2, 3}]

Step3 ==
    /\ step = 2
    /\ step' = 3
    /\ payload' = [k |-> 1, v |-> TRUE]
    /\ fn' = [fn EXCEPT !["a"] = "changed"]

Step4 ==
    /\ step = 3
    /\ step' = 4
    /\ payload' = <<1, 2>>
    /\ fn' = [i \in 1..2 |-> i + 10]

Step5 ==
    /\ step = 4
    /\ step' = 5
    /\ payload' = 999999
    /\ UNCHANGED fn

Next == Step1 \/ Step2 \/ Step3 \/ Step4 \/ Step5

Inv ==
    /\ (step = 0) => (payload = 0 /\ fn[1] = 0)
    /\ (step = 1) => (payload = 1 /\ fn[1] = 2)
    /\ (step = 2) => (payload = "str" /\ fn["b"] = {2, 3})
    /\ (step = 3) => (payload.v = TRUE /\ fn["a"] = "changed" /\ DOMAIN fn = {"a", "b"})
    /\ (step = 4) => (payload[2] = 2 /\ fn[2] = 12)
    /\ step # 5
====
