# The exact Ferment transition catalogue

[FermentCensus](../RCompress/Formats/Brotli/Segmentation/FermentCensus.lean) tests whether two incoming counters have equal outcomes and separately represents cyclic rotations by repeated maximum-width requests. Every attainable injective map in the certified catalogue is a rotation. The fixed-length catalogue contains 22 entries at length six and 21 one byte earlier.

The certificate checks all bits with the Lean kernel. An induction over subsequent layers extends it to arbitrary lengths. In [MBSmall](Data/MBSmall.csv) from [MBSmallStudy](../Experiments/MBSmallStudy.lean), the rotation sentinel is three and a first length of ten records absence in the checked range. Reproduce with `lake exe BrotliCountersStudy MBSmall | cmp - Research/Data/MBSmall.csv`.
