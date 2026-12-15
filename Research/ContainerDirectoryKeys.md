# Reconcile directory rows as they arrive

The [original packet validator](PacketLayout.md)
receives a complete directory value. That can
temporarily retain all its serialized data and
the earlier resource headers at once. Start by
factoring the comparison out of the parser.

[DirectoryKeys](../RCompress/Formats/Container/DirectoryKeys.lean) begins with a physical-order queue of
previously observed entries. Every incoming row
must match its head exactly, including the absolute
pointer and the raw header spelling. Drop a matched
row immediately. Once that queue empties, prepend
further advertised rows to a reversed list of
promises for later chunks. The two sides are
mutually exclusive. At the directory boundary
reject if observed entries are still missing.
Reverse the promises once for later matching.

## Invariants

During the scan one list must be a prefix of
the other. The two constructive theorems describe
the exact remaining list in either direction.
Failure cannot be repaired by appending later
rows. `matches_debt` relates finalization to
the previous [whole-directory comparison](ContainerDirectoryMerge.md),
including duplicate announcements and prior
mismatches.

On a matching directory the maximum stored weight
at complete-row boundaries is exactly the larger
of the initial and final queue weights. On arbitrary
input the maximum is bounded by the larger of the
two complete input weights. These statements do
not yet price storage of the active row, parsing
of its lengths or temporary reversal storage.
The row fold alone does not eliminate an already
materialized directory. It supplies a consumer
that a streaming reader can call directly.

## Replay

[QMatchStudy](../QMatchStudy.lean) uses variable header lengths through 128
rows, testing every split of each selected list.
It compares 820 successful and 764 failed
announcements, plus 6,336 intermediate observations.
At 128 rows, total header weight is 3,737 bytes.
The best tested split holds 1,881 at its peak.
The gap from exact half is due to indivisible
rows. Replay [QMatch](Data/QMatch.csv) with `lake exe QMatchStudy | cmp - Research/Data/QMatch.csv`.
