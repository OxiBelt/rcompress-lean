# An exact raw-storage guard and the sharp small-row exception

[FullFootprint](../RCompress/Formats/Brotli/Snapshots/FullFootprint.lean) bounds label width by four bits and the full fixed support by 128 bytes. For N entries the sum is at most ceil(N/2)+128. At N at least 18 this is bounded by 8N. The packed representative scheme is no larger. Overflow falls back to raw masks. Below that threshold use the exact retained payload, since caps can be feasible without being efficient.

The generic guard compares any materialized candidate with the raw byte count. Keep the candidate at equality. If it loses, rebuild raw masks. This preserves semantics and gives a storage guarantee. It does not bound peak temporary space at the same level or automatically include the shared cost of the ordinal board.

[MKProofStudy](../Experiments/MKProofStudy.lean) builds witnesses for all sixteen length-four mask pairs and cycles through them to create larger rows. It exercises both sides of the crossover in [MKProof](Data/MKProof.csv) and verifies every selected entry. Reproduce with `lake exe PaletteLayoutsStudy MKProof | cmp - Research/Data/MKProof.csv`.
