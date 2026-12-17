# Three separate charges for a resident dictionary plan

[DirectoryCost](../RCompress/Formats/Shared/Search/Trade/DirectoryCost.lean) stores a bill of natural numbers and a separate list of job and path choices. Use additive composition only for costs that coexist, such as tables retained at the same time. For serial peak memory an additive charge would have different semantics.

A common continuation cannot reverse componentwise dominance here. If a later charge depends on a choice made in the first part, it is essential to expose that dependency before pruning. The shared table opening is such a dependency.

[MAAxisStudy](../Experiments/MAAxisStudy.lean) records the checks in [MAAxis](Data/MAAxis.csv). Reproduce with `lake exe BrotliChoicesStudy MAAxis | cmp - Research/Data/MAAxis.csv`.
