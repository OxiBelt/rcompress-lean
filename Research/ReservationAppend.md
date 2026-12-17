# Growing the optimum table by one row

[ExtendTable](../RCompress/Algorithms/Reservation/ExtendTable.lean) appends (F(j)+y, j) at target y when the search finds j. The earlier skipped interval and the failed part of this scan jointly rule out every predecessor below j. Strict cost growth makes the chosen prefix optimal. If the size sentinel returns, decompose any supposed feasible last allocation into an earlier row and a legal transition. Every such row was eliminated.

[NNAppendStudy](../Experiments/NNAppendStudy.lean) checks the append rule against the exhaustive oracle in [NNAppend](Data/NNAppend.csv). A zero in the first-impossible column means no failure occurred through the tested ceiling. Storage analysis counts logical row writes. A future implementation should arrange unique ownership or preallocate the table to avoid copying old rows. Reproduce with `lake exe GrowthTableStudy NNAppend | cmp - Research/Data/NNAppend.csv`.
