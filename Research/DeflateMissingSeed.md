# A repeat needs a zero seed in its own gap

[MissingSeed](../RCompress/Formats/Deflate/Coupled/MissingSeed.lean) distinguishes two residuals. Slack s is the smaller of
the distance to an endpoint and the amount d by which the
longer gap exceeds 138. With two long commands, slack is
bounded by the remaining capacity. If both gaps are positive
and there is no direct zero or 17, each needs an 18. The
stronger bound is then on d itself.

[KCPaidStudy](../KCPaidStudy.lean) distributes lengths over the two long runs and one
repeat of length three through six. It checks positions 1
through 254. In [KCPaid](Data/KCPaid.csv), positions 1 through 6 and 249 through
254 pass the simple slack screen while having zero candidate
allocations. Only the central 34 positions can use this shape. Reproduce with `lake exe KCPaidStudy | cmp - Research/Data/KCPaid.csv`.
