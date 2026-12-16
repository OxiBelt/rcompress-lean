# Compute prices from the first successful position

Let r denote the [first successful rank](LZProbePrefix.md).
The three cases are exhaustive.

| Outcome | Cost |
|---|---:|
| No eligible edge | nA |
| At least one eligible edge and a live suffix | H + nA |
| At least one eligible edge and an empty suffix | H + rA |

The last case uses r different edge keys. [ProbePrefixCost](../RCompress/Algorithms/Waves/ProbePrefixCost.lean) proves that the
reference filter over all edge keys is a permutation of the
observed prefix because both lists are duplicate-free with equal
membership. In the other cases either all fees are queried alone
or correctness forces every key.

[JHitCostStudy](../JHitCostStudy.lean) compares direct event costs to the three formulas for four
price settings. At five edges the 7,680 inputs per price setting
include 240 all-false fee cases and 3,720 in each remaining class.
Reproduce [JHitCost](Data/JHitCost.csv) with `lake exe JHitCostStudy | cmp - Research/Data/JHitCost.csv`. One shared question is charged once
regardless of its location in the trace.
