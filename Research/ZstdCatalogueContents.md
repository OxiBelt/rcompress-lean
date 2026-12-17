# Prove exact lookup contents after installation

[ParsedCatalogue](../RCompress/Formats/Zstd/Catalogue/ParsedCatalogue.lean) uses the ordered map's insertion equation and the no-replacement invariant. A returned dictionary must be the unique interpretation of the manifest source for that slot. Conversely every such interpretation is retrievable. This proof concerns cardinality and exact contents. It makes no cache locality or measured search latency claim.

[NHCompileStudy](../Experiments/NHCompileStudy.lean) varies manifest lengths through 1,024 and key strides through 65,537. [NHCompile](Data/NHCompile.csv) records the actual lookup and storage counts. The algorithm performs one duplicate test and one insertion per admitted entry, plus the actual source parsing and policy cost. An exact-file comparison on a reserved label can read the complete source. Reproduce with `lake exe CatalogueInstallStudy NHCompile | cmp - Research/Data/NHCompile.csv`.
