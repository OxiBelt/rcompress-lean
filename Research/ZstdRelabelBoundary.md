# Measure the bytes of just one frame

[BodySegments](../RCompress/Formats/Zstd/Catalogue/Relabel/BodySegments.lean) combines the raw header splitter with the [frame length and retention proof](ZstdArchive.md). Only the body length plus optional trailer is taken from the remaining bytes. A skippable frame is copied intact, with its own original tag and length. This handles a common error in header-only transformations where a later frame would otherwise be copied twice.

[NIFrameStudy](../Experiments/NIFrameStudy.lean) includes empty payloads, two blocks, a skippable frame and five following byte sequences in [NIFrame](Data/NIFrame.csv). A malformed tail must remain isolated at this layer. The complete series reader subsequently examines it. Reproduce with `lake exe RelabelSeriesStudy NIFrame | cmp - Research/Data/NIFrame.csv`.
