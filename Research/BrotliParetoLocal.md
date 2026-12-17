# Condition on the availability of one table

[LocalPolicies](../RCompress/Formats/Shared/Search/Trade/LocalPolicies.lean) uses two alternatives per class with setup excluded and three alternatives in the prepaid case. It places each actual job alongside its decision in the retained witness. No activation guess changes the per-class fee once that branch is selected.

This separation is what makes early dominance pruning safe. A local gain available only after a setup must remain conditional until the family-level comparison.

[MASelectStudy](../Experiments/MASelectStudy.lean) records the checks in [MASelect](Data/MASelect.csv). Reproduce with `lake exe BrotliChoicesStudy MASelect | cmp - Research/Data/MASelect.csv`.
