# Activate each span at its longest match

A match span covers each length from three to its upper endpoint.
Reuse the verified [endpoint calendar](../RCompress/Formats/Deflate/JointEdgeScan.lean).
Insert the span's distance when the sweep reaches that endpoint.
All longer active spans remain active while the length decreases.
At each length check literal-length symbol availability before
reading the table. An unavailable length must not erase distances
needed by later shorter lengths.

[SkylineCalendar](../RCompress/Formats/Deflate/Learned/SkylineCalendar.lean) proves the bank equals the left fold over all activation
batches so far. It also proves ordered agreement of both emission
methods by induction on the number of processed lengths.

[JCalendarStudy](../JCalendarStudy.lean) tests four source patterns, three books and four widths
with the prior source supplied as history. Reproduce [JCalendar](Data/JCalendar.csv)
with `lake exe JCalendarStudy | cmp - Research/Data/JCalendar.csv`. The activation count excludes graph indexing, token
emission and each separate scan of the current slots.
