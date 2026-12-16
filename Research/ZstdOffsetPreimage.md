# The catalog covers exactly the compiler states

## Combine the upper and lower directions

Every suffix gives a [structurally eligible](ZstdBoundarySpace.md)
record if it is live. Its stored fields belong to its
requested distance set. This puts it in the [finite
catalog](ZstdDemandAlphabet.md). Conversely [the three-copy
construction](ZstdCompleteDomains.md) supplies a suffix
of length at most six from any distinct alphabet containing
a positive fallback. [OffsetPreimage](../RCompress/Formats/Zstd/Reverse/OffsetPreimage.lean) combines the two directions.

This is a characterization of the reverse state machine.
The input domain for this theorem is a tagged list, and
the length bound is in nominal source bytes. A particular
prefix still needs the incoming history, entropy alphabet
and block bounds. Applicability to a complete serialized
stream is a separate issue.

## A shorter route to coverage

[YReachableStudy](../YReachableStudy.lean) starts at the free requirement and expands all
single-literal and length-three copy tags for successive
levels. It removes impossible and duplicate results at
each step. Alphabet sizes one through four reach 16, 69,
184 and 385 records respectively. At size four, three
tokens are missing 36 records, but four suffice for all.
At size three the corresponding gap is twelve. Reproduce
[YReachable](Data/YReachable.csv) with `lake exe YReachableStudy | cmp - Research/Data/YReachable.csv`.

This breadth-first test is finite evidence. It suggests
that the constructive upper bound of six tokens leaves
two unnecessary literals, and that the remaining gap
depends on repeated neighboring requirements.
