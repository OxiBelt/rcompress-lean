# Full stream decoding from selected label pages

[PagedDecoder](../RCompress/Formats/Brotli/Snapshots/Pages/PagedDecoder.lean) uses cap 16, flat tile classification and eight positive periods with an unpaged alternative. The fixed configuration is one verified builder, so the existing proofs for ordered sources and the shared grammar apply unchanged. A separate summation transfers the per-row byte bound to the selected population vector.

At full coverage the selected label and directory storage is 1,644 bytes. Another 291 bytes hold the packed representatives. The 1,935-byte result is checked by execution. The conditional ceiling is a theorem independent of that measurement. Outer row metadata and temporary compilation storage remain separate.

[MLProofStudy](../Experiments/MLProofStudy.lean) replays the standard table and the 64-way sharing example through complete compressed streams. It samples every 25th entry and the end of each row for wire execution and verifies all row masks in [MLProof](Data/MLProof.csv). Reproduce with `lake exe LabelMenuStudy MLProof | cmp - Research/Data/MLProof.csv`.
