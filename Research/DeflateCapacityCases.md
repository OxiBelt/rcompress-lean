# Four budgets leave two long zero commands

[CapacityCases](../RCompress/Formats/Deflate/Coupled/CapacityCases.lean) takes a complete-profile leaf lower bound K and command
budget B from the pairs (2,23), (4,27), (8,31), (16,35). Its
inputs include two necessary long commands, at least one direct
positive seed and the distance-tree alternative. When K exceeds
two, a second nonempty tree needs another K positive slots.
An empty distance tree needs a zero command after the end marker.

The proof adds an eight-bit premium in the otherwise ambiguous
four-category cases. With at least two seeds, Q ≤ 17 unless
K = 8 and either Z = 0 with Q ≤ 24, or J = Z with Q ≤ 18.
These alternatives need different suffix arguments. A one-seed
case is carried forward separately.

[KCSizesStudy](../KCSizesStudy.lean) enumerates small nonnegative counts and a price relaxation.
[KCSizes](Data/KCSizes.csv) lists survivors. They need not all be realizable. The
universal proof uses inequalities on arbitrary naturals and
does not rely on the loop limits. Reproduce with `lake exe KCSizesStudy | cmp - Research/Data/KCSizes.csv`.
