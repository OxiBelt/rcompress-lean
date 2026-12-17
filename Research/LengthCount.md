# One extra bit covers every shorter permitted string

[LengthBits](../RCompress/Algorithms/Checkpoint/Variable/LengthBits.lean) bounds the total by less than twice the largest interval. If any shorter length is legal, its presence forces the count strictly above the largest interval. This proves both the one-bit surcharge and a spare pattern for a possible additional failure class. It includes the empty string with a one-state, zero-bit code when it is the only possible string.

[NGCardStudy](../Experiments/NGCardStudy.lean) checks the count identity and minimal powers of two in [NGCard](Data/NGCard.csv). This is a worst-case fixed-width result. A distribution-dependent expected code length would pose a different optimization problem. Reproduce with `lake exe VariableSuccessStudy NGCard | cmp - Research/Data/NGCard.csv`.
