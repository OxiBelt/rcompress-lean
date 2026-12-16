# Charge each ten-byte direct dependency chain

Inside an overlapping copy every byte refers to an earlier byte
in its distance chain. With a one-byte allowance, no greater
rebased distance is available. A new copy entered from any
positive carry has no free incoming lane and a steady capacity
of one. Its transfer adds ten issues and leaves one lane used.

[LearnedRunIssues](../RCompress/Formats/Deflate/Learned/LearnedRunIssues.lean) sums this effect over all supported token lists. An
unseeded source cannot begin with a copy. Combine the leading
literal requirement with the lower bound certified for the
period recurrence over all direct programs and schedules.

[JLongLowerStudy](../JLongLowerStudy.lean) recursively explores every literal or copy continuation
of the 70-byte region, using an initial literal in the ordinary
case. It aggregates totals, smallest and largest period costs
without enumerating every execution partition. Reproduce [JLongLower](Data/JLongLower.csv)
with `lake exe JLongLowerStudy | cmp - Research/Data/JLongLower.csv`. Counts concern direct issues under the specified
allowance. A larger available rebasing distance can change them.
