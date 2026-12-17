# Determine when any source can succeed

[PossibleLengths](../RCompress/Algorithms/Checkpoint/Variable/PossibleLengths.lean) probes the proposed threshold and the minimum admitted length in both directions. At the threshold there must be a witness, giving an upper bound on the minimum length. A history at the minimum length must itself succeed. Together these prove equality, including the zero threshold for independent traces.

[NGValidStudy](../Experiments/NGValidStudy.lean) checks the inferred threshold against the positive part of distance minus literal count. [NGValid](Data/NGValid.csv) includes distances exceeding the current window, invalid copy lengths and unachievable grants. This single-copy control complements the theorem on arbitrary traces. Reproduce with `lake exe VariableFaultStudy NGValid | cmp - Research/Data/NGValid.csv`.
