# Allow redundant prepaid paths without changing the optimum

[FamilyAlternatives](../RCompress/Formats/Shared/Search/Trade/FamilyAlternatives.lean) takes the union of two alternatives. The first forbids the projected table. The second charges for it once before any number of users, including zero. A zero-user proposal in the second branch is covered by the same assignment in the first.

The larger raw proposal count is deliberate. It permits a simple reduction without a dependency flag and can make intermediate pruning more effective. No claim of a lower raw search count applies to this factorization alone.

[MAGroupStudy](../Experiments/MAGroupStudy.lean) records the checks in [MAGroup](Data/MAGroup.csv). Reproduce with `lake exe BrotliChoicesStudy MAGroup | cmp - Research/Data/MAGroup.csv`.
