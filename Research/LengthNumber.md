# Assign a dense successful state number

[SuccessRank](../RCompress/Algorithms/Checkpoint/Variable/SuccessRank.lean) uses a shared branch decision from the trace and reach alone. In the sparse regime, the representative has length s and the fixed key number suffices. In the dense regime the representative length can be anywhere from s through c, so the geometric numbering supplies exactly that interval.

[NGNumberStudy](../Experiments/NGNumberStudy.lean) compares sets of generated labels with independently collected scalar results in [NGNumber](Data/NGNumber.csv). The resulting sums count distinct states separately per configuration. They do not define a joint code for different parses. Reproduce with `lake exe VariableSuccessStudy NGNumber | cmp - Research/Data/NGNumber.csv`.
