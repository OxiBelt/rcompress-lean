# Two histories can fail differently on the same block

[FailureClasses](../RCompress/Algorithms/Checkpoint/Variable/FailureClasses.lean) recovers the full response, including its fault type and successful state, from the decision and the successful key. The requested observation is clipped at the policy window even if an external caller asks for more. The success comparison is restricted to histories admitted by the threshold.

[NGRejectStudy](../Experiments/NGRejectStudy.lean) uses a length-three copy from distance d followed by a length-four local copy. At grants below three both fail the first credit check. At grants three through six the short prior is invalid while a full prior reaches the second credit check. At seven the full prior succeeds. [NGReject](Data/NGReject.csv) includes d = 32,768. Reproduce with `lake exe VariableFaultStudy NGReject | cmp - Research/Data/NGReject.csv`.
