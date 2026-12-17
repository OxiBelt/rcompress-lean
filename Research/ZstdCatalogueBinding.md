# Bind every entry before it can be selected

[SourceBinding](../RCompress/Formats/Zstd/Catalogue/SourceBinding.lean) uses a lookup slot and a separately typed source. A nonzero slot must equal the dictionary ID. Slot zero is an explicit default and can hold a named dictionary, but approval still examines the dictionary's own number. This prevents default installation from erasing the selected public profile.

[NHIdentityStudy](../Experiments/NHIdentityStudy.lean) checks source length, numeric range, slot correspondence and identity changes against a direct case analysis in [NHIdentity](Data/NHIdentity.csv). The order is part of the catalogue setup contract. The format-specific runtime reports remain separate from setup failures. Reproduce with `lake exe CatalogueInstallStudy NHIdentity | cmp - Research/Data/NHIdentity.csv`.
