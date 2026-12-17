# Transfer to complete catalogue decoding

[ProjectedDecode](../RCompress/Formats/Zlib/Preset/ProjectedDecode.lean) keeps the bare, unknown-ID and universal-agreement routes unchanged. On a denied universal test it invokes the shared trace fallback. Equality is established at the dispatch function before rewriting the complete reader. Thus malformed headers and packet boundaries retain the baseline interpretation.

The input to the fallback is a resident bounded file body. Equivalence with replaying a list of packets does not imply that the entire optimized reader is an incremental constant-memory transport. It trades token and address storage against repeated parsing and output materialization.

[NDEndStudy](../Experiments/NDEndStudy.lean) exercises the eight advertised windows with modifications to every position in several files, missing data and extra bytes. See [NDEnd](Data/NDEnd.csv). Reproduce with `lake exe ProjectResultStudy NDEnd | cmp - Research/Data/NDEnd.csv`.
