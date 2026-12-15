# Indexing matches by their longest length

## Event index

At a position with maximum match length H, prepare H+1
lists. Store each distance in the list at its span's upper
endpoint. A descending pass from H through three then
activates each distance at the first length for which it
is eligible. This relies on all legal match intervals
sharing a lower endpoint, as they do in the fixed graph.
These lists alone would be insufficient if earlier length
constraints created holes in a span.

[JointEdgeScan](../RCompress/Formats/Deflate/JointEdgeScan.lean) proves index size and exact contents including order
and duplicate occurrences. `increment` counts the entries
added to any prefix of the table. `total` shows each
offered span contributes exactly once when the table covers
all upper endpoints. The prototype uses a recursive build
and an array of lists. At most 259 cells are required under
the fixed DEFLATE grammar. A future implementation can build
the lists in place without imposing this recursion order
when subsequent processing is invariant to offer order.

## Cost controls

[FCalendarStudy](../FCalendarStudy.lean) checks every index at 3,970 graph positions across
30 source and depth settings. 9,420 spans represent 984,821
copy options and the largest bucket contains sixteen entries.
The 169,599 array cells include empty buckets. These counts
compare alternative representations, not end-to-end work.
If recovery of just a few sparse intervals is cheap, paying
for a dense length index might not be worthwhile.
Reproduce [FCalendar](Data/FCalendar.csv) with `lake exe FCalendarStudy | cmp - Research/Data/FCalendar.csv`.
