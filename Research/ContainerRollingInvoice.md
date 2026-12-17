# Bound successful channel movement by the archive's actual debit

[ExtractorAccount](../RCompress/Formats/Container/Rolling/ExtractorAccount.lean) derives the final zero-debt condition from successful export. Combined with the prefix inequality this removes both queue potentials. The decoded debit includes hidden content and metadata. A channel can deliver early literals that never pass through the committed interval gather, so the bound can be strict.

The two counters exclude resident collection indexing, output copies, probing pending literal prefixes, ring growth, decoding and the extra work of measurement. [OEScopeStudy](../Experiments/OEScopeStudy.lean) checks independent packet layouts and the observer on a keyed archive, stored data inside compressed chunks, early literal exposure and a hidden prefix resource in [OEScope](Data/OEScope.csv). Reproduce with `lake exe ChannelUnionStudy OEScope | cmp - Research/Data/OEScope.csv`.
