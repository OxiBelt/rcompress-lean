# How the next candidate moves

[MovingPrices](../RCompress/Algorithms/Reservation/MovingPrices.lean) splits floor((v+1)/2^(k+1)) into twice the next quotient and its low bit. Substitution in the [index formula](ReservationShiftIndex.md) cancels every higher bit. Adjacent candidates exist only for k+1 < L(v). A clear bit signals a strict parent increase and a set bit means two thresholds encode the same history.

[NVMoveStudy](../Experiments/NVMoveStudy.lean) tests 21,504 adjacent queries at 21 bit positions in [NVMove](Data/NVMove.csv). Every nonzero gap at the same index has exactly the same size even across distinct horizons. Reproduce with `lake exe GrowthShiftStudy NVMove | cmp - Research/Data/NVMove.csv`.
