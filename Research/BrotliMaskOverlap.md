# Exactly which entries pooling saves

[ReuseIdentity](../RCompress/Formats/Shared/Masks/ReuseIdentity.lean) peels off one need at a time. At its key the cost of the old and new prefixes equals the cost at their maximum plus the cost at their minimum. All other keys remain unchanged. The minimum counts exactly the duplicated entries, including the effect of clipping each row by its population. This accounts for triple and higher overlaps without pairwise double counting.

For a valid file there are at most 64 bindings and 28 base lengths per binding. A uniform upper limit K therefore bounds the stored mask payload by 14,336K bytes. Empty or short rows can reduce it substantially. The bound does not include source bytes, row descriptors, counters, lookup tables or temporaries.

[MHAliasStudy](../Experiments/MHAliasStudy.lean) deliberately reuses identical contents under different keys to compare name sharing at each multiplicity. The full alias case in [MHAlias](Data/MHAlias.csv) saves 850,752 entries. The ordering changes individual overlap contributions while leaving the total unchanged. Reproduce with `lake exe SharedReuseStudy MHAlias | cmp - Research/Data/MHAlias.csv`.
