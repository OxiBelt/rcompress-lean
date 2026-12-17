# Number all response classes including faults

[TotalRank](../RCompress/Algorithms/Checkpoint/Variable/TotalRank.lean) uses one code for unconditional rejection or unconditional credit exhaustion. A positive threshold separating the two errors needs two codes. A trace with admitted histories uses its dense success numbering and adds one further code when the seed is positive. Short prior lengths all map to the same invalid result on that branch.

[NGLabelStudy](../Experiments/NGLabelStudy.lean) compares both the explicit failure value and optional success record in [NGLabel](Data/NGLabel.csv). The code represents the response as a whole. An external protocol that also publishes a prefix or reports the token index of the first error would have a stronger observation. Reproduce with `lake exe VariableFaultStudy NGLabel | cmp - Research/Data/NGLabel.csv`.
