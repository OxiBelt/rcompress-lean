# Optimal coverage at every header budget

[MenuAssignment](../RCompress/Formats/Deflate/Coupled/MenuAssignment.lean) orders starts as 0, 103, 118, 133, 241, 138.
The first five represent disjoint 15-position intervals.
The last introduces positions 148 through 152 and overlaps
ten earlier positions. A fixed rank function assigns the
earliest covering entry and a sentinel to a miss.

For budget n, compare the rank to min(n,6). Membership in
the active prefix supplies an actual 12-byte encoding. The
proof counts assigned indices and uses both global and
per-header ceilings against arbitrary competing books.
[KCAssignStudy](../KCAssignStudy.lean) extends the test to budgets beyond saturation.
[KCAssign](Data/KCAssign.csv) compares the two orders under equal entry counts.

This frontier treats each literal position equally. A
workload concentrated in a small set may prefer another
initial order. Do not turn the coverage order into a
frequency-independent dispatch policy. Reproduce with `lake exe KCAssignStudy | cmp - Research/Data/KCAssign.csv`.
