# A frozen row with exact coverage

[ReadOnlyRows](../RCompress/Formats/Brotli/Snapshots/ReadOnlyRows.lean) packages a retained payload charge with a function reading an index and the actual source length. A separate construction boundary captures the finished storage and prevents the interface from being defined by rebuilding a table at each call. An arbitrary builder is usable once its present and missing cases are proved.

The proof covers uniform and mixed choices. Fetching any slice of requested length n gives at most n bytes even for inconsistent test stores. Use that actual length when interpreting the stamp. This helper-level robustness leaves the independent serialized file validator unchanged.

[MKIndexStudy](../Experiments/MKIndexStudy.lean) builds all rows at four prefix caps and four uniform policies plus a rotating mixed choice. It tests the original data and the first 33 bytes of that buffer with the same declared depths. The per-source values in [MKIndex](Data/MKIndex.csv) count row payloads before any pooling. Reproduce with `lake exe PaletteLayoutsStudy MKIndex | cmp - Research/Data/MKIndex.csv`.
