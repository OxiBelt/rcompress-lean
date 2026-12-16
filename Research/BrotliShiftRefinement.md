# From RFC byte equations to the existing dictionary walker

[ShiftAction](../RCompress/Formats/Brotli/Scalars/ShiftAction.lean) identifies the exact head and remainder consumed by the production-shaped Lean walker on a permissible partition. The complete branch appeals to the local arithmetic theorem. A short terminal group is kept intact. Induction then handles all later groups.

The resulting grammar theorem can justify a search against the original decoder without using that decoder to define correctness of the new arithmetic. This layer concerns the shift operation alone. Prefixes, suffixes, recipe fields and source selection are separate obligations.

[LSRoundStudy](../LSRoundStudy.lean) records the checks in [LSRound](Data/LSRound.csv). Reproduce with `lake exe LSRoundStudy | cmp - Research/Data/LSRound.csv`.
