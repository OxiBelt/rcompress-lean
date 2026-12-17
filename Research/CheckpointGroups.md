# Carry the survey over original packet boundaries

[GroupSurvey](../RCompress/Algorithms/Checkpoint/GroupSurvey.lean) reuses the span size to offset the original logical length and output grant. Associative composition gives the exact scan state at each boundary. The proof covers the original packet order without any monotonicity assumption about distances or lengths. A rejecting packet immediately ends the recursive survey.

[NFGroupsStudy](../Experiments/NFGroupsStudy.lean) inserts empty groups at the beginning, inside and at the end of each trial. [NFGroups](Data/NFGroups.csv) varies the two cut positions, initial source length, window, grant and last token. The token-inspection bound excludes traversing packet headers, including arbitrarily many empty packets. Implementations need their own framing limits. Reproduce with `lake exe CheckpointStateStudy NFGroups | cmp - Research/Data/NFGroups.csv`.
