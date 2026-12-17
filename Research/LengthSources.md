# Construct a source for every successful rank

[SuccessUnrank](../RCompress/Algorithms/Checkpoint/Variable/SuccessUnrank.lean) scatters the fixed sparse assignment into a length-s array or inverts the variable interval on the dense branch. This produces concrete histories and permits an arbitrary query to use a normal replay engine. A different history with the same label is interchangeable under the current observation.

[NGDecodeStudy](../Experiments/NGDecodeStudy.lean) checks actual successful expansions and endpoints for 48 configurations in [NGDecode](Data/NGDecode.csv). The arithmetic representation assumes shared trace and cap parameters. Neither the old contents nor the original length are supplied to the inverse. Reproduce with `lake exe VariableSuccessStudy NGDecode | cmp - Research/Data/NGDecode.csv`.
