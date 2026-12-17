# Two visibility regimes for unknown lengths

[VisibilitySplit](../RCompress/Algorithms/Checkpoint/Variable/VisibilitySplit.lean) uses the normalized representative. Below the transition there is no remaining uncertainty about its extent. Above it, the old suffix appears in the final observation and also contains everything the current block needs. At equality both arguments apply. Additional bytes preceding a full representative have no observable effect.

[NGShapeStudy](../Experiments/NGShapeStudy.lean) evaluates each pair on the independent output-and-suffix observation. [NGShape](Data/NGShape.csv) varies the first copy distance up to six, including an alternative literal, and reaches through eight. A short suffix with an additional zero is a separate state until the requested extent is saturated. Reproduce with `lake exe VariableSuccessStudy NGShape | cmp - Research/Data/NGShape.csv`.
