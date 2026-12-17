# Lift counter summaries back to byte strings

[LegalStates](../RCompress/Formats/Brotli/Segmentation/LegalStates.lean) uses canonical leading octets to realize any bounded width sequence. Followers may be arbitrary byte values. Thus the exact counts are genuine possibilities of these byte semantics, without assuming a character-validity filter.

The packed integer is a simple implementation for fixed-width storage. The representative bytes witness the segmentation behavior only. Replacing original payload bytes by the representatives would not preserve their transformed contents.

[MBRealStudy](../Experiments/MBRealStudy.lean) records the checks in [MBReal](Data/MBReal.csv). Reproduce with `lake exe BrotliCountersStudy MBReal | cmp - Research/Data/MBReal.csv`.
