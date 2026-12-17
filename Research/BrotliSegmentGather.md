# A bounded array gather for each output position

[GatherByte](../RCompress/Formats/Brotli/Segmentation/GatherByte.lean) computes a leader index from the flag array, looks up its requested width and extracts the clamped source interval. The local operation sees the complete or truncated piece exactly as the scalar reference does. The selected index in the local result is proved present.

Array bounds do not authorize a fixed-width load beyond the last source byte. A vector implementation needs a masked or padded read with the same effective interval. Additional bytes used for metadata are outside the fragment count.

[MDGatherStudy](../Experiments/MDGatherStudy.lean) records the checks in [MDGather](Data/MDGather.csv). Reproduce with `lake exe BrotliLanesStudy MDGather | cmp - Research/Data/MDGather.csv`.
