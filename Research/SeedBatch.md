# Charge the base and pending output separately

[BorrowedResult](../RCompress/Algorithms/Seeds/BorrowedResult.lean) proves both directions of the success characterization by projecting the independent feed relation. The storage bound uses a fixed cap max(1,maximum copy length) per token. It is a bound on the arrays in the resulting state. Temporary gathers, allocator slack, the input and previously delivered chunks require separate accounting.

[NEBatchStudy](../Experiments/NEBatchStudy.lean) begins with nonempty pending output and repeats distance-one copies of length 258 with ample credit. [NEBatch](Data/NEBatch.csv) includes empty runs, exact starts and starts with more source than window. The largest case has 32,768 history and 4,137 pending slots. A bounded streaming sink must drain at appropriate cuts. Reproduce with `lake exe SeedReplayStudy NEBatch | cmp - Research/Data/NEBatch.csv`.
