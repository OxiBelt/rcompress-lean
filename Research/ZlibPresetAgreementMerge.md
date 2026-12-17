# Associative merge with a concrete history

[AgreementMerge](../RCompress/Formats/Zlib/Preset/AgreementMerge.lean) bounds the two ways to cross a triple by the minimum law. This gives associativity of the full summary even when the representative-selection rule is observed. Processing independent shards followed by a tree reduction is therefore legitimate if their order is respected.

Only the numerical score commutes. A caller requiring stable provenance should specify the leftmost representative and preserve that order. A reduction returning an arbitrary group member may still answer correctly, but it needs a separate statement about its retained value.

[NBTreeStudy](../Experiments/NBTreeStudy.lean) compares ordered and reordered triples and exposes the difference between representative identity and score equality in [NBTree](Data/NBTree.csv). Reproduce with `lake exe PresetGroupStudy NBTree | cmp - Research/Data/NBTree.csv`.
