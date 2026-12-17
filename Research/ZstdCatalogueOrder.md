# Reordering a valid catalogue preserves every policy consumer

[PermutationSafe](../RCompress/Formats/Zstd/Catalogue/PermutationSafe.lean) proves equality of complete policies by functional extensionality of the lookup, using the manifest relation. There is no representation equality claim about the balancing of the two trees. Any pure downstream consumer of the policy, including the decoder and report driver, receives equal inputs to its semantics.

[NHOrderStudy](../Experiments/NHOrderStudy.lean) varies sizes through 128 and queries known labels, zero and boundary negatives in [NHOrder](Data/NHOrder.csv). It separately reverses a mismatched entry and a malformed entry to exhibit different first setup diagnostics. Preserve caller order while validating if those errors are externally visible. Reproduce with `lake exe CatalogueInstallStudy NHOrder | cmp - Research/Data/NHOrder.csv`.
