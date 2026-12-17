# Physical lower bounds before subset search

[PageMinimum](../RCompress/Formats/Brotli/Snapshots/Order/PageMinimum.lean) feeds the relaxed prior and final widths into the exact physical formula. Monotonicity of that formula gives a valid lower bound including the directory. Fixed book bytes can be subtracted from every candidate because reordering does not change them. Reject on equality when the incumbent is preferred in a tie.

A row of eight zeros followed by eight ones with unit one has relaxed price zero. Every real order needs one directory byte and one payload byte. This is a complete two-label finite witness against treating the relaxation as an exact estimate.

[MQFeeStudy](../Experiments/MQFeeStudy.lean) tests two static thresholds on all 21 word lengths and checks the bound against original-order prices. [MQFee](Data/MQFee.csv) excludes the cost of obtaining the dyadic seed. The static counts are a sensitivity test. An actual scan can improve the incumbent on the way. Reproduce with `lake exe ScreenOffersStudy MQFee | cmp - Research/Data/MQFee.csv`.
