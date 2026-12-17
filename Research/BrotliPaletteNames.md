# Dense labels under arbitrary support order

[LocalLabels](../RCompress/Formats/Brotli/Snapshots/LocalLabels.lean) permits any list containing exactly the observed masks once each. Assign a word the position of its stamp in this list. Every legal position occurs because the support has no surplus values. Distinctness makes each rank unambiguous. Reading the index list and then the table reproduces optional access to the original stamps.

Order therefore affects the integer sequence available to a later packing algorithm while preserving semantics. Always serialize the mapping and the labels consistently. Reordering the table alone would invalidate the previously produced labels.

[MKReadStudy](../Experiments/MKReadStudy.lean) enumerates all strings over four possible values through length eight. It checks both direct and reverse table order independently in [MKRead](Data/MKRead.csv). These are abstract stamp strings for testing the indexing theorem. Reproduce with `lake exe PaletteDiscoveryStudy MKRead | cmp - Research/Data/MKRead.csv`.
