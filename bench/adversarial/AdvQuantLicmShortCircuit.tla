---- MODULE AdvQuantLicmShortCircuit ----
EXTENDS Integers

Nodes == 1..3
EmptyNodes == {}
Colors == {"a", "b", "c"}

VARIABLE f, a, x, s, flag

TypeOK ==
    /\ f \in [Nodes -> Colors]
    /\ a \in [Nodes -> (-2)..2]
    /\ x \in 0..2
    /\ s \in (-2)..2
    /\ flag \in BOOLEAN

Init ==
    /\ f = [i \in Nodes |-> "a"]
    /\ a = [i \in Nodes |-> i - 2]
    /\ x = 0
    /\ s = -2
    /\ flag = FALSE

Advance0 ==
    /\ x = 0
    /\ x' = 1
    /\ s' = s + 1
    /\ flag' = TRUE
    /\ UNCHANGED f
    /\ a' = [i \in Nodes |-> IF a[i] < 2 THEN a[i] + 1 ELSE -2]

Advance1 ==
    /\ x = 1
    /\ x' = 2
    /\ s' = s + 1
    /\ flag' = FALSE
    /\ f' = [f EXCEPT ![2] = "b"]
    /\ a' = [i \in Nodes |-> IF a[i] < 2 THEN a[i] + 1 ELSE -2]

Done ==
    /\ x = 2
    /\ UNCHANGED <<f, a, x, s, flag>>

Next == Advance0 \/ Advance1 \/ Done

Inv ==
    /\ (\A i \in EmptyNodes : ~((1 \div x = 0) /\ (i = 0)))
    /\ (\A i \in Nodes : ~(f[i] = "c" /\ (1 \div x = 0)))
    /\ (\A i \in Nodes : (x = 0) \/ ~(f[i] = "c" /\ (1 \div x = 0)))
    /\ (\A i \in Nodes : \A j \in Nodes : (i # j) => ~(f[i] = "a" /\ (flag /\ f[j] = "b")))
    /\ (\A i \in Nodes : (a[i] \in {-2, -1, 0, 1, 2}) /\ ~((s = -2) /\ (a[i] \in {-2, 2})))
====
