# Preserve full Zstandard series decoding

[CompactFrames](../RCompress/Algorithms/Reservation/CompactFrames.lean) changes only the push between successfully buffered blocks. It still omits the terminal update and maintains the frame's dictionary, repeats, tables, size, checksum, credit, window policy and skippable behavior. Induction over block lists gives exact functional equality before lifting through the wire parser.

The [one-write bound](ReservationCompactZstd.md) suggests little reason to specialize this path in a Zstandard-only port. Sharing a general implementation can still be correct. [OCFramesStudy](../Experiments/OCFramesStudy.lean) uses the [external samples](ReservationFrameSamples.md) and their concatenations in [OCFrames](Data/OCFrames.csv). Reproduce with `lake exe CompactCodecStudy OCFrames | cmp - Research/Data/OCFrames.csv`.
