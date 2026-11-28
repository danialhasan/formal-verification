---- MODULE AdvWideDomain ----
EXTENDS Naturals
VARIABLES
    v01, v02, v03, v04, v05, v06, v07, v08,
    v09, v10, v11, v12, v13, v14, v15, v16,
    v17, v18, big1, big2, arr

Init ==
    /\ v01 = 0 /\ v02 = 0 /\ v03 = 0 /\ v04 = 0
    /\ v05 = 0 /\ v06 = 0 /\ v07 = 0 /\ v08 = 0
    /\ v09 = 0 /\ v10 = 0 /\ v11 = 0 /\ v12 = 0
    /\ v13 = 0 /\ v14 = 0 /\ v15 = 0 /\ v16 = 0
    /\ v17 = 0 /\ v18 = 0 /\ big1 = 0 /\ big2 = 0
    /\ arr = [i \in 1..16 |-> 0]

\* Crosses 64-bit scalar width (v09), 64-bit single-function width (arr: 80 bits),
\* 128-bit scalar width (v17, v18), and wide integer bounds (0..10^9).
\* States 3, 4, 5 differ only in upper lanes (>64 and >128 bits).
FlipBit65 ==
    /\ v01 < 2
    /\ v01' = v01 + 1
    /\ v09' = IF v09 = 0 THEN 255 ELSE 0
    /\ arr' = [arr EXCEPT ![16] = IF @ = 0 THEN 31 ELSE 0]
    /\ UNCHANGED <<v02, v03, v04, v05, v06, v07, v08, v10, v11, v12, v13, v14, v15, v16, v17, v18, big1, big2>>

FlipBit130 ==
    /\ v01 = 2 /\ v17 = 0
    /\ v17' = 255
    /\ v18' = 128
    /\ big1' = 1000000000
    /\ big2' = 999999999
    /\ arr' = [arr EXCEPT ![16] = 31]
    /\ UNCHANGED <<v01, v02, v03, v04, v05, v06, v07, v08, v09, v10, v11, v12, v13, v14, v15, v16>>

FlipHighOnly ==
    /\ v17 = 255 /\ v18 = 128
    /\ v18' = 129
    /\ big2' = 1000000000
    /\ UNCHANGED <<v01, v02, v03, v04, v05, v06, v07, v08, v09, v10, v11, v12, v13, v14, v15, v16, v17, big1, arr>>

Next == FlipBit65 \/ FlipBit130 \/ FlipHighOnly

TypeOK ==
    /\ v01 \in 0..255 /\ v02 \in 0..255 /\ v03 \in 0..255 /\ v04 \in 0..255
    /\ v05 \in 0..255 /\ v06 \in 0..255 /\ v07 \in 0..255 /\ v08 \in 0..255
    /\ v09 \in 0..255 /\ v10 \in 0..255 /\ v11 \in 0..255 /\ v12 \in 0..255
    /\ v13 \in 0..255 /\ v14 \in 0..255 /\ v15 \in 0..255 /\ v16 \in 0..255
    /\ v17 \in 0..255 /\ v18 \in 0..255
    /\ big1 \in 0..1000000000 /\ big2 \in 0..1000000000
    /\ arr \in [1..16 -> 0..31]
    /\ ~(v01 = 2 /\ v17 = 255 /\ v18 = 129 /\ arr[16] = 31 /\ big2 = 1000000000)
====
