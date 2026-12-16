# Exact fixed-history domain counts

## Remove the degenerate swaps

Begin with the [fixed-history cover](ZstdFixedRepeatCover.md).
Filter by the structural conditions for the link. The eight
identity patterns survive. A first-pair swap has four options
unless the first two incoming values agree, in which case
two are redundant. The last-pair test is analogous on the
second and third values. The predecessor family contributes
zero at a fresh boundary when the first repeat is at most
one, otherwise four.

[FixedRepeatMaximum](../RCompress/Formats/Zstd/Reverse/FixedRepeatMaximum.lean) proves the exact list, its duplicate freedom and the
cardinality formula. The constant bound ranges from twelve
to twenty over all histories. For the initial triple the
counts are sixteen and twenty. A finite domain which omits
a requested distance can only remove successful candidates.

## Cross-check

[YFixedStudy](../YFixedStudy.lean) scans contiguous domains of sizes one through
five and eight. For each incoming triple it filters the
whole alphabet, comparing it with the small constructed
list. The eight-distance alphabet has a total of 9,728
matches across 512 fresh queries and 9,984 across the
other 512. Reproduce [YFixed](Data/YFixed.csv) with `lake exe YFixedStudy | cmp - Research/Data/YFixed.csv`. These counts
describe requirements compatible with one known entering
state. The memory for separate prices or execution
profiles must be included in any index calculation.
