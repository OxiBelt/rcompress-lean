# Scalar semantics of masked population count

[MaskedCounts](../RCompress/Algorithms/Reservation/MaskedCounts.lean) shifts the selected word by the starting lane and takes the residue modulo 2^k. Bits beyond k become zero. The population operation counts the 64 positions of this value. The proof splits the domain into a low range in direct correspondence with the scalar bits and a zero suffix. A second lemma connects this to the [fragment geometry](ReservationFragments.md).

[NRMaskStudy](../Experiments/NRMaskStudy.lean) compares seven word patterns in [NRMask](Data/NRMask.csv), including both isolated endpoint bits and an all-ones word. In the model one population operation is an explicit primitive with the above semantics. The Lean reference traverses the positions. A target implementation must implement the 64-lane full mask without an out-of-range shift. Reproduce with `lake exe GrowthWordsStudy NRMask | cmp - Research/Data/NRMask.csv`.
