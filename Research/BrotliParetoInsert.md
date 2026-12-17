# Insert one cost witness into an antichain

[CostAntichain](../RCompress/Formats/Shared/Search/Trade/CostAntichain.lean) discards an incoming point if any old bill already covers it. Otherwise insert it and remove old rows dominated by its bill. This retains one assignment for each efficient cost, including when several different assignments have exactly the same bill.

A list implementation can take quadratic comparisons and linear retained points if every pair is incomparable. An input reversal can change order or the representative of a tie. The cost set is invariant. [MAInsertStudy](../Experiments/MAInsertStudy.lean) records order stability separately from coverage in [MAInsert](Data/MAInsert.csv). Reproduce with `lake exe BrotliChoicesStudy MAInsert | cmp - Research/Data/MAInsert.csv`.
