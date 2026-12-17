# Count the arrays transferred between blocks

[FrameReservations](../RCompress/Algorithms/Reservation/FrameReservations.lean) defines a transfer relation on actual successful buffered steps. The final payload completes output without entering the relation as a push. Induction splits output into transferred arrays and a remaining tail, covering zero blocks and one block too.

For m equal to the smaller of ceiling and output length, replacement slots cost at most 4m and peak at most 3m. Ring requests cost at most those slots plus the bytes in nonterminal arrays. These quantities omit all other decoder work. Released pages or CPU cycles cannot be inferred from them.

[NZCostStudy](../Experiments/NZCostStudy.lean) compares materialized cost with a forecast using only lengths on raw and run-length choices in [NZCost](Data/NZCost.csv). Skipped bytes count output excluded from the final transfer. A skipped byte need not have induced an individual ring write under batching. Reproduce with `lake exe ScheduledZstdStudy NZCost | cmp - Research/Data/NZCost.csv`.
