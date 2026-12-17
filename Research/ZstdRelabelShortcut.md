# A header-only path on previously accepted frames

[TrustedInput](../RCompress/Formats/Zstd/Catalogue/Relabel/TrustedInput.lean) peels the header, checks the target window and source compatibility, and prepends the new bytes to the same suffix. The proof requires the original syntax, semantic acceptance and adequate credit. A header with no body is a direct counterexample to treating successful patching as validation.

[NIRawStudy](../Experiments/NIRawStudy.lean) compares these two paths through a 32,768-byte payload in [NIRaw](Data/NIRaw.csv). The eighteen-byte bound concerns header extent, excluding dictionary effect comparison and transmitting the unchanged suffix. A native implementation could retain the body by reference if its lifetime and destination allow. No throughput or allocation reduction follows solely from the extent. Reproduce with `lake exe RelabelSeriesStudy NIRaw | cmp - Research/Data/NIRaw.csv`.
