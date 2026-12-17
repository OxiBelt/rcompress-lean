# Hoisting length through the ascending scan

[RowLength](../RCompress/Formats/Brotli/Snapshots/Order/RowLength.lean) addresses a representation issue in the executable model. Repeated use of List.length inside the period loop can add linear work even when a cached support lookup does not otherwise touch the row. The refined entry receives a length explicitly, so the loop decision can depend on the stored value. Correctness has the precondition that the supplied length matches the input. The public selector obtains it at entry.

The diagnostic count in [MSHoist](Data/MSHoist.csv) is two source-level references per useful period, for the useful-unit test and the price calculation. It is a potential saving under strict evaluation without common-subexpression reuse. The compiler may already eliminate some calls. Paid trials still build an ordinary family in this version.

[MSHoistStudy](../Experiments/MSHoistStudy.lean) compares final state, scale, number of passes and every word of the support buffer. Reproduce with `lake exe RangeCostsStudy MSHoist | cmp - Research/Data/MSHoist.csv`.
