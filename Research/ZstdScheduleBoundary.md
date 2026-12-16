# The exact cost envelope of one early commitment

[BoundaryPrice](../RCompress/Formats/Zstd/Templates/Schedule/BoundaryPrice.lean) compares the unrestricted minimum for A followed by B, the prefix optimum followed by a warm suffix optimum, and the prefix optimum followed by a cold suffix optimum. Joining the first two local plans gives a feasible global path. Any initial table can only help the suffix relative to an empty one.

For the opposite bound split the true optimum at the same point. Its left cost is at least the local left minimum. Its right cost can beat the cold suffix by at most one installation fee. These inequalities give the additive bound even when individual batches have many possible exit states.

[KQSplitStudy](../KQSplitStudy.lean) varies both lengths, four job types and four incoming states in [KQSplit](Data/KQSplit.csv). The reset comparison is a price bound and does not add another frame header. Reproduce with `lake exe KQSplitStudy | cmp - Research/Data/KQSplit.csv`.
