# Bridge validated manifests to the existing decoder

[InstalledPolicy](../RCompress/Formats/Zstd/Catalogue/InstalledPolicy.lean) supplies the window cap, repeat rule, map and public-ID callback as one policy. Acknowledgment of a number means the profile would allow a source to be considered. Installation already checked the actual source. Keeping these two facts separate preserves the distinction between a reserved number and a missing local dictionary.

[NHPolicyStudy](../Experiments/NHPolicyStudy.lean) omits unapproved entries before submitting its positive manifests, then queries every ID including misses. [NHPolicy](Data/NHPolicy.csv) records permission, table membership and the final result separately. Setup rejection itself was tested by the manifest controls. The previous callback-based API is unchanged. Reproduce with `lake exe CatalogueInstallStudy NHPolicy | cmp - Research/Data/NHPolicy.csv`.
