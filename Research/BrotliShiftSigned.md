# A common signed displacement for all scalar widths

[SignedAddend](../RCompress/Formats/Brotli/Scalars/SignedAddend.lean) uses p below 32768 and 2097152 + p − 65536 otherwise. The attainable residues occupy two disjoint endpoint intervals, 0 through 32767 and 2064384 through 2097151. Every smaller modulus divides 2097152, so reduction to the largest ring preserves every move.

For a fixed-width implementation, extend the sign once before reducing. Zero extension agrees on the smaller rings and fails on negative offsets in four-byte units. [LSDeltaStudy](../LSDeltaStudy.lean) groups the arithmetic cross-checks by high byte in [LSDelta](Data/LSDelta.csv). Reproduce with `lake exe LSDeltaStudy | cmp - Research/Data/LSDelta.csv`.
