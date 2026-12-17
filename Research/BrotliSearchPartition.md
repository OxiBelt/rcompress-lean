# Organize real transform arrays without changing ranks

[ClassPartition](../RCompress/Formats/Shared/Search/ClassPartition.lean) groups by full class equality. It carries the original rank alongside the parameter and never renumbers the entries. A finite list insertion compares against at most the number of existing classes. With T operations the grouping stage can therefore require quadratic comparison work. This is a construction expense.

The synthetic single-class case captures many different shifts under one pair of affixes. The ordinary built-in set is a useful negative control. Grouping by all three fields alone does not reduce its class count. Projecting only by action may still expose reusable work.

[LWBankStudy](../Experiments/LWBankStudy.lean) records the checks in [LWBank](Data/LWBank.csv). Reproduce with `lake exe BrotliSearchStudy LWBank | cmp - Research/Data/LWBank.csv`.
