# Charge setup only when a projection is used

[CostLanguage](../RCompress/Formats/Shared/Search/Trade/CostLanguage.lean) prices an assignment by summing per-job bills and paying the opening charge once if any job uses the projected table. The model relation permits overcharging a proposal provided a real assignment exists at no higher cost and exact representatives exist for every real assignment.

This asymmetry permits independent choices inside an already-paid branch without tracking a used flag through every intermediate cost set. The subsequent frontier proof must show that the final witnesses are exact.

[MAPriceStudy](../Experiments/MAPriceStudy.lean) records the checks in [MAPrice](Data/MAPrice.csv). Reproduce with `lake exe BrotliChoicesStudy MAPrice | cmp - Research/Data/MAPrice.csv`.
