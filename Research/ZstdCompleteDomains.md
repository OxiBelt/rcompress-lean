# Three copies can generate every eligible record

## Write the boundary instead of searching for it

Assume a nonempty positive distance alphabet with fallback
d. To construct an identity-tagged pattern, work backward
from the empty suffix. A prepended literal and copy at
value three insert a chosen bound coordinate into the third
field. An explicit copy at d instead leaves that coordinate
unconstrained. While the old first slot is free, the two
old lower slots shift into the first two positions.

[CompleteDomains](../RCompress/Formats/Zstd/Reverse/CompleteDomains.lean) uses this operation at most three times. For a nonidentity
tag, two such writes prepare the lower requirements. A copy
without the extra literal then uses the appropriate value
one, two or three. The forced field and the nonredundancy
conditions in the [restricted family](ZstdBoundarySpace.md)
ensure the desired normalized output.

Every resulting tagged path takes three copies of length
three and either two or three literals. This establishes
reachability of the requirement by the reverse operations.
It is a statement across different paths, entering repeat
histories and sufficient earlier bytes. It does not assert
that one concrete block reaches every key simultaneously.

## Controls

[YReachStudy](../YReachStudy.lean) generates every record in six alphabets, including
a sparse alphabet ending at 131,071. All 3,879 requested
keys compile as specified. For eight distances 513 of
2,529 keys require at least one preceding literal. Reproduce
[YReach](Data/YReach.csv) with `lake exe YReachStudy | cmp - Research/Data/YReach.csv`. The witnesses are a finite test suite
for future state-table implementations.
