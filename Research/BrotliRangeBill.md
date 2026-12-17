# Initialization and level traffic

[SummaryCharges](../RCompress/Formats/Brotli/Snapshots/Order/SummaryCharges.lean) charges L reads to create the initial support words and G writes for the seed. Each doubling reads two logical slots and writes one per group. The interval reads R come from the divisor identity. These formulas are connected to the actual array length and recorded pass count. Reconstructing each original support at each useful period instead consumes L ordinal inspections per period.

Only support construction is compared. Both strategies still pay for cardinality evaluation, deciding each offer, evaluating surviving orders and emitting a winner. The charges do not include linked-list traversal, allocation behavior, shifts, OR cost, bounds checks, array uniqueness or actual hardware loads. Counting original labels and mask words at equal prices is one explicit convention.

[MSSetupStudy](../Experiments/MSSetupStudy.lean) independently follows scale changes and iterates over each page request. [MSSetup](Data/MSSetup.csv) separates seed reads, interval reads, doubling reads and writes. Reproduce with `lake exe RangeCostsStudy MSSetup | cmp - Research/Data/MSSetup.csv`.
