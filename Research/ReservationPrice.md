# A closed formula for optimal terminal writes

[BinaryPrice](../RCompress/Algorithms/Reservation/BinaryPrice.lean) counts set bits of n over indices zero through its integer logarithm. Halving n removes the bottom bit. The same halving applied to n = v+1 takes the optimal path to its predecessor. Induction gives

    minimum writes = 2v + 1 − popcount(v+1) − floor(log₂(v+1)).

The proof uses an additive identity before subtracting, so truncating natural arithmetic cannot fabricate agreement. Both this price and the [event count](ReservationBinary.md) are attained by the same path. The proof-of-concept population count walks bit positions, and an abstract machine may instead charge one count operation if it supports the operand width.

[NOOnesStudy](../Experiments/NOOnesStudy.lean) builds a reference table and compares each row in [NOOnes](Data/NOOnes.csv). The final column compares with 2v as an arithmetic baseline. This saving differs from comparing against a clipped powers-of-two schedule. Check overflow in 2v+1 separately from overflow in v+1. Reproduce with `lake exe GrowthBinaryStudy NOOnes | cmp - Research/Data/NOOnes.csv`.
