# Every single-literal dynamic block costs at least 92 bits

[WidthFloor](../RCompress/Formats/Deflate/Coupled/WidthFloor.lean) uses a header relation with the complete profile. Let H
exclude the three block bits and let P be the sum of the literal
and end widths. The real writer charges 3 + H + P before byte
padding. The metadata permutation bounds each live width from
below. Combine the two-mark argument with the complete-tree
command charge when the number of transmitted fields is small.

The resulting disjunction is H ≥ 87 or H + P ≥ 90. Together with
P ≥ 2 this proves the floor and fixes H and P at equality. This
is a bound on dynamic spelling under the stated rule. An empty
input, additional blocks, preset copies and fixed codes change the
optimization problem.

[KCBodyStudy](../KCBodyStudy.lean) compares the actual trained header, body and serialized
size for boundary inputs in [KCBody](Data/KCBody.csv). A future search may use 92
as a stopping certificate for this particular workload. Reproduce with `lake exe KCBodyStudy | cmp - Research/Data/KCBody.csv`.
