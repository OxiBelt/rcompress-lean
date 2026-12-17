# Normalize an arbitrary successful history

[CanonicalBase](../RCompress/Algorithms/Checkpoint/Variable/CanonicalBase.lean) denotes the minimum required prior length by s and the visible old length request by c. Keeping the last max(s,c) bytes works for every successful input, even when the actual available length is smaller than this maximum. A supported trace can start from any byte string of length at least s. This separates feasibility from the equivalence classes within the feasible set.

[NGNormalizeStudy](../Experiments/NGNormalizeStudy.lean) compares the trimmed and original histories against scalar decoding in [NGNormalize](Data/NGNormalize.csv). The abstract suffix observer can ask for more than the current policy window. The streaming adapter later clips such requests to the active policy. Reproduce with `lake exe VariableSuccessStudy NGNormalize | cmp - Research/Data/NGNormalize.csv`.
