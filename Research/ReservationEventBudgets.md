# Compute a different budget's full frontier

[RepriceCredit](../RCompress/Algorithms/Reservation/RepriceCredit.lean) combines prefix stability with the reconstruction of old and new held capacity at every event. Altering the credit can change the target horizon, so the new plan must be derived independently. Retaining the old charges would lose precisely the effect of interest.

[OBLimitsStudy](../Experiments/OBLimitsStudy.lean) records each of eleven echoes once at exact credit and tests five budgets under three strategies in [OBLimits](Data/OBLimits.csv). Both the complete log and the set of admissible frontier choices are checked. Success is a precondition for the cross-budget substitution. Reproduce with `lake exe GrowthMeterStudy OBLimits | cmp - Research/Data/OBLimits.csv`.
