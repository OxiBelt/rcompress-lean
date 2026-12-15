# Merge eight ordered threshold columns

For an [insertion template](ContainerDirectoryMinimum.md)
with later addresses sorted in physical order,
the thresholds at a fixed power of 128 are
nonincreasing as addresses grow. Reverse the
addresses and incorporate the moving repeat
pointer by a single ordered merge. Each radix
level now gives a nondecreasing stream.

[DirectoryMerge](../RCompress/Formats/Container/DirectoryMerge.lean) combines eight streams with a balanced
binary merge tree. The output has the same
multiplicities as the unsorted event list.
A threshold at zero or a tie must not be
deduplicated. The proof transfers the optimal
candidate, complete emitted spelling and exact
refusal criterion to this implementation.

## Comparison bound

For m moving addresses there are 8m events.
The comparison metric allows m tests to include
the optional repeat pointer and at most 8m per
merge layer across three layers. The sweep adds
at most 8m tests. Thus at most 33m comparisons
are needed. The construction assumes an ordered
physical address stream. An arbitrary template
must first establish that invariant or use the
general sorter.

The prototype materializes lists. A port could
reuse the same reversed address sequence for
each threshold level and advance cursors instead
of storing every intermediate list. That storage
choice requires its own refinement. The bound
excludes copying, allocation and emitting the
final directory.

## Replay

[TMergeStudy](../TMergeStudy.lean) varies twelve row counts up to 1,024,
six spacings and the repeat option. The 144
cases contain 197,088 events. Producing the
same sorted lists costs 352,626 modeled merge
comparisons versus 1,988,154 for the reference
sort. The sweeps add 67,016 comparisons. A test
asserts equality of the complete writer result,
not just of the chosen size.

Replay [TMerge](Data/TMerge.csv) with `lake exe TMergeStudy | cmp - Research/Data/TMerge.csv`.
