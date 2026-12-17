# Caching transform eligibility by selector

[ActiveTable](../RCompress/Formats/Shared/Masks/ActiveTable.lean) first records a demand of one against each transform name. It then walks the possible names, consulting the transform array only for a touched group. A final indexed read gives each binding its original eligibility decision. This is independent of sharing word sources. The two tables have different keys.

There are at most 64 custom groups plus a built-in entry. A zero mark allows us to skip the group entirely. The proof needs correctness at every referenced name. Unused positions hold false and can never be selected by these bindings. In a future port, attach the flags to the same compiled file that supplied the references.

[MHFlagsStudy](../Experiments/MHFlagsStudy.lean) checks both every table entry and the complete resulting need list in [MHFlags](Data/MHFlags.csv), including repeated selectors and internal default resolution beyond valid file IDs. Reproduce with `lake exe SharedReuseStudy MHFlags | cmp - Research/Data/MHFlags.csv`.
