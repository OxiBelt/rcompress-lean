# Appending stabilizes existing positions

[StableLabels](../RCompress/Formats/Brotli/Snapshots/StableLabels.lean) connects array lookup with the independent list semantics. The absence index is the first free table position. Appending there leaves all previous labels valid and avoids a relabeling pass. This is a statement about append-only tables. Deletion, replacement and arbitrary sorting require different maintenance rules.

Keep the insertion order deterministic and the ordinal stream associated with that exact table. The proof preserves the earlier support relation after each genuine new value. During construction an array with enough reserved capacity can reduce copying, subject to a separate allocator model.

[MKStableStudy](../Experiments/MKStableStudy.lean) uses tables of all sizes from zero through 256, searches every existing entry and inserts a fresh zero. The two insertion orders and missing-index results are recorded separately in [MKStable](Data/MKStable.csv). Reproduce with `lake exe PaletteDiscoveryStudy MKStable | cmp - Research/Data/MKStable.csv`.
