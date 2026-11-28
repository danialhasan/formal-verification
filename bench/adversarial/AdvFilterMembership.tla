---- MODULE AdvFilterMembership ----
EXTENDS Naturals

VARIABLE x

Init == x = 0
Next == x = 0 /\ x' = 1

\* At x = 1, TLC checks the tuple against the product before applying
\* the filter. The string component must raise an interval membership error.
Inv == x = 0 \/ ~(<<"wrong", 1>> \in {p \in (1..1) \X (1..1) : FALSE})

====
