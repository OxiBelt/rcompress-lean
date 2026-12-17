# Table lookup preserves every optimizer tie

[WordTransform](../RCompress/Formats/Brotli/Snapshots/Order/WordTransform.lean) uses a concrete array result for preparation. Pass it to a lightweight callback that checks the active-prefix predicate before reading a slot. Building the table in the callback would multiply setup by the number of reward requests. The solver equivalence follows by equality of every partial optimization array and hence its backtracked labels.

The stronger local statement suffices because no position at or beyond 2^n is priced. An out-of-range requirement cannot be contained in any queried mask. Scatter can ignore it consistently with this numerical callback. Validity of the original alphabet is still required for interpreting the score as a width objective.

[MOGridStudy](../Experiments/MOGridStudy.lean) compares the packed witnesses, adds one impossible requirement per case and checks the direct width objective through five labels by enumeration. In [MOGrid](Data/MOGrid.csv), the winner count is recorded as zero outside the enumeration range. Reproduce with `lake exe ZetaSetupStudy MOGrid | cmp - Research/Data/MOGrid.csv`.
