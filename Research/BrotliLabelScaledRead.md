# Recovering labels from cumulative widths

[ScaledReader](../RCompress/Formats/Brotli/Snapshots/Pages/ScaledReader.lean) uses the actual row count to guard the overall index. The derived page and offset are then live. A zero page width directly returns ordinal zero. Otherwise the extractor reads exactly the byte window of the field after relocating the original segment into the concatenated data array. The proof does not rely on any value outside this field's span.

Use checked arithmetic for scaled positions in a finite-word port. Lean uses natural numbers for these expressions. Application limits on rows and labels imply tighter bounds for the concrete codec domain, while the abstract indexing theorem is general.

[MLReadStudy](../Experiments/MLReadStudy.lean) compares zero, mixed and maximal byte widths at page boundaries in [MLRead](Data/MLRead.csv). It checks all positions through 2,048 entries, then periodic samples and the tail including the two missing indices on larger rows. Reproduce with `lake exe LabelEndpointsStudy MLRead | cmp - Research/Data/MLRead.csv`.
