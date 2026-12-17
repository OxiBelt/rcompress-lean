# Restore success and both faults without a large integer

[AllResponses](../RCompress/Algorithms/Checkpoint/Variable/AllResponses.lean) stores an empty body on always-failing traces. The only possible data dependence there is whether the history reaches the threshold for credit failure. When success is possible, decode the direct representation and run the current commands on that representative. Missing prior history produces the required invalid result.

[NGWholeStudy](../Experiments/NGWholeStudy.lean) compares both the full scalar success record and fault identity in [NGWhole](Data/NGWhole.csv). The decision and span are shared metadata derived from the token list. Cache them only for an unchanged list, policy and grant. The specified behavior is transactional, including on errors. Reproduce with `lake exe VariableBytesStudy NGWhole | cmp - Research/Data/NGWhole.csv`.
