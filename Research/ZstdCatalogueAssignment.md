# Reject changed bytes under an exact source assignment

[AssignedSubstitution](../RCompress/Formats/Zstd/Catalogue/AssignedSubstitution.lean) recovers payload equality from formatted source equality using unique dictionary decoding. The assigned singleton theorem then reduces admission to actual source equality. It is conditional on the explicit supplied association. No existence or real-world authenticity of that association is proved. The counterexample concerns the inadequacy of using just an ID for identity.

[NHSubStudy](../Experiments/NHSubStudy.lean) uses five reserved test numbers, four periods and five constant byte values. [NHSub](Data/NHSub.csv) contrasts exact-assignment selection with a separately configured local arrangement. The command frame itself does not change between payloads. None of these tests represents a public dictionary registration. Reproduce with `lake exe CatalogueStreamStudy NHSub | cmp - Research/Data/NHSub.csv`.
