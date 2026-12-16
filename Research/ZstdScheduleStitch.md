# Producing the same block list with local countdowns

[RenderSegments](../RCompress/Formats/Zstd/Templates/Schedule/RenderSegments.lean) threads a final-batch Boolean through the local renderer. Mark positions refer only to the current batch. A final block flag can be set only on the last block of a batch known to be final. At a non-final cut the next chunk can be entirely unknown.

The main invariant compares local and shifted mark heads. A legal suffix mark cannot masquerade as a left mark. This proof requires valid routes on both sides. It allows the right execution to start from the exit state actually produced by the left.

[KQStitchStudy](../KQStitchStudy.lean) compares the serialized block lists and decodes the joined frame in [KQStitch](Data/KQStitch.csv). Reproduce with `lake exe KQStitchStudy | cmp - Research/Data/KQStitch.csv`.
