# Drop exactly the overwritten input prefix

[ErasedPrefix](../RCompress/Algorithms/Reservation/ErasedPrefix.lean) uses the normalization after a nonempty discarded prefix. At the cut, the scalar and jumped states have identical capacity and cursor. The remaining payload erases every other difference. The executable list model discards n minus w bytes with natural-number subtraction and takes the unchanged path if this is zero.

The theorem requires no validity hypothesis on the incoming structure. It assumes no consumer reads between discarded writes. [OCSplitStudy](../Experiments/OCSplitStudy.lean) exercises zero, short, exact, wrapped and invalid initial states in [OCSplit](Data/OCSplit.csv). The list version still traverses the prefix and serves as a refinement step. Reproduce with `lake exe CompactRingStudy OCSplit | cmp - Research/Data/OCSplit.csv`.
