# Resource bounds from actual search traces

[ShortWork](../RCompress/Formats/Brotli/Snapshots/Order/ShortWork.lean) gives each full search 2^n visits and n times 2^n divided by two predecessor choices. Summing over the trace counts the actual number of searches. Three are sufficient by construction. For 16 labels one recycled packed table occupies 262,144 payload bytes. Additional reward counters are governed by the independent cap. Simultaneously retaining all three search tables is unnecessary.

A third request can occur only if the right last width is four. Its total must sit exactly at a directory step and the terminal population must be below page capacity. These are necessary tests. They do not make every such case profitable. The model excludes physical cache traffic, list temporaries, bounds checks, score setup and the price scans of returned witnesses.

[MPRoundsStudy](../Experiments/MPRoundsStudy.lean) checks the exact traces and operation formulas through 16 labels. [MPRounds](Data/MPRounds.csv) reports one optimizer table and the additional grid payload separately. Reproduce with `lake exe TailSearchStudy MPRounds | cmp - Research/Data/MPRounds.csv`.
