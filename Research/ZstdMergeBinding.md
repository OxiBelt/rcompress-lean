# Characterize the merge fixed points

## Structural facts

[MergeBinding](../RCompress/Formats/Zstd/Reverse/MergeBinding.lean) relates the [copy fold](ZstdMergeCopies.md) to
[the adjacency test](ZstdAnchorAdjacency.md). Prepending
a token to a normal suffix either preserves the boundary
or absorbs the equal-distance head. Absorption changes
only its length and cannot expose another offending
boundary. The result of the fold is normal. Conversely
a normal list is unchanged, so the fold is idempotent.

The literal pool is equal as a list, preserving order
as well as multiplicity. The decrease in token count
equals the decrease in sequences. The fold removes at
least one sequence on every nonnormal input. Together
these facts allow a price comparison that keeps the
entire literal encoding fixed.

[UBindingStudy](../UBindingStudy.lean) enumerates lengths zero through six over one
literal and four copy tokens. It includes two lengths
at the same distance and syntactic examples without a
legal history. Of 19,531 words, 13,490 change. The
combined token count falls from 112,305 to 90,039.
Reproduce [UBinding](Data/UBinding.csv) with `lake exe UBindingStudy | cmp - Research/Data/UBinding.csv`. These checks isolate
structure from compression ratio on real sources.
