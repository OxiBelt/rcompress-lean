# Reusing flags across the complete Shift field

[PerWordFlags](../RCompress/Formats/Brotli/Segmentation/PerWordFlags.lean) pairs an immutable source with a snapshot for lengths through 32. The first-only path consumes the leading unit directly. A whole-word operation projects the cached mask and uses the unchanged source. Longer inputs bypass the fixed record and use the proved general vector engine. Other actions, prefixes and suffixes retain their scalar meaning.

Amortization depends on the number of whole-word calls. Constructing both masks when only one request follows can cost more than computing a single projection. A consumer should retain a prepared record across calls, with a fresh record whenever source bytes change. A numerical field alone cannot validate that association.

[MGWordStudy](../Experiments/MGWordStudy.lean) checks every parameter at lengths 4, 7, 31 and 33 and compares the complete requested transform array with the independent scalar map. The changed counts in [MGWord](Data/MGWord.csv) depend on the original bytes as well as the field. Reproduce with `lake exe BrotliSnapshotsStudy MGWord | cmp - Research/Data/MGWord.csv`.
