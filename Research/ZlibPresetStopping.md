# Exact short-circuit effort

[RecoveryCost](../RCompress/Formats/Zlib/Preset/RecoveryCost.lean) counts a callback exactly when its candidate is inspected. Once ambiguity is known no further callback is paid. A successful duplicate increments the success count but cannot force early termination. The independent reference checks every possible prefix by enumeration.

Cost comparisons based solely on catalogue length would overstate work on conflict-heavy workloads. The stronger prefix criterion also permits changing the representation of candidate values, provided every prefix preserves the conflict decision.

[NDCostStudy](../Experiments/NDCostStudy.lean) tests lists through length seven, with absence, empty success and distinct byte values. [NDCost](Data/NDCost.csv) reports 71,308 actual calls against 145,636 slots in a full traversal. Reproduce with `lake exe ProjectFeeStudy NDCost | cmp - Research/Data/NDCost.csv`.
