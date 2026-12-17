# An additional cumulative constraint

[ExtraCaps](../RCompress/Algorithms/Reservation/ExtraCaps.lean) holds the live and transient limits fixed. At demand n replace the write limit by the smaller of its original value and c(n)+g. Monotonicity of c suffices to preserve budget monotonicity. A schedule accepted for allowance g remains accepted at every larger allowance. This transformation is exact at all positive lengths. It includes no choice of parse, allocation history or stopping distribution.

[NSBudgetStudy](../Experiments/NSBudgetStudy.lean) verifies the transformed decision directly against every paid demand of the selected histories in [NSBudget](Data/NSBudget.csv). Flat regions in the benchmark need no special case because the earlier algorithm only assumed nondecreasing caps. Reproduce with `lake exe GrowthRegretStudy NSBudget | cmp - Research/Data/NSBudget.csv`.
