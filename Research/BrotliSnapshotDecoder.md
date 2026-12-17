# Reusing a prepared source across complete streams

[PreparedStream](../RCompress/Formats/Brotli/Segmentation/PreparedStream.lean) creates an explicit pair of compiled sources and a resolver closed over the completed page list. The construction boundary is separate from inflation. Parse once and reuse the returned value for repeated calls. The convenient one-shot shared entry point performs both operations for a single input.

A window header changes the environment's window and large-window flag while preserving its source set. Command equality under that environment makes the block interpreter identical, including final alignment, input rejection and the output bound. This result inherits the existing grammar and dictionary interpretation. It does not settle any unresolved standards ambiguities. The reference inflation path retains its prior storage behavior.

[MGDecodeStudy](../Experiments/MGDecodeStudy.lean) uses windows with bit counts 10 and 24 in ordinary form and 10, 25 and 62 in extended form. It combines five dictionary byte sequences with both dictionary-size settings and two layouts. The separate parse and inflation outcomes in [MGDecode](Data/MGDecode.csv) distinguish rejecting a file from rejecting a stream. Reproduce with `lake exe BrotliSnapshotsStudy MGDecode | cmp - Research/Data/MGDecode.csv`.
