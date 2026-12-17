# Measured projection volumes for external zlib frames

[ProjectionControls](../RCompress/Formats/Zlib/Preset/ProjectionControls.lean) combines the candidate counter, predicate equivalence and information bound. A successful call supplies a complete output of the trace's predetermined length. A successful projected call reads the same history class and contributes the fixed projection width. The final reconstruction count is independent of duplicate successful sources.

[NDCheckStudy](../Experiments/NDCheckStudy.lean) reuses the [external zlib fixtures](ZlibPresetCatalogueExternal.md). It runs four groups per file, including duplicates and delayed conflicts. The experiment forces the fallback for comparison, even on groups the full decoder could accept through preflight. It also checks the actual complete-file path against the independent oracle. Half the groups had multiple distinct outputs and required no final reconstruction.

[NDCheck](Data/NDCheck.csv) reports the volumes separately. They exclude intermediate checksum state, scans over the token list, conversion of history representations, temporary data structures and later use of successful output. Byte volumes alone cannot establish a throughput gain. Reproduce with `lake exe ProjectFeeStudy NDCheck | cmp - Research/Data/NDCheck.csv`.
