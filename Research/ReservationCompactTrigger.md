# Characterize exactly when a stable suffix helps

[CompactCeiling](../RCompress/Algorithms/Reservation/CompactCeiling.lean) rules out a common false positive. Exceeding the current allocation before the final horizon forces growth. The growth branch already constructs only the surviving output and unused slots. No additional savings are available there. Conversely a transfer beyond the final ceiling cannot require more capacity and the exact difference is its overflow.

A future implementation can check for final capacity and an oversize incoming array, then jump and fold its suffix. The smaller test after the usual growth decision is simply whether the stable array is shorter than the batch. [OCOnlyStudy](../Experiments/OCOnlyStudy.lean) checks these implications under all three policies in [OCOnly](Data/OCOnly.csv). Reproduce with `lake exe CompactCodecStudy OCOnly | cmp - Research/Data/OCOnly.csv`.
