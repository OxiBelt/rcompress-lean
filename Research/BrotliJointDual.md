# Opposite construction orders give identical sets

[PairedGraphs](../RCompress/Formats/Brotli/Segmentation/PairedGraphs.lean) first proves that every path of the backwards construction computes the two individual transition functions in the correct order. The graph theorem then characterizes it by the same real byte-string witnesses as the forward construction.

The two logical operation counts are not directly commensurate. A full-set pass performs wide Boolean and shift operations. On a sparse early layer, enumerating the small live set may be preferable. [MCBuildStudy](../Experiments/MCBuildStudy.lean) records both quantities in [MCBuild](Data/MCBuild.csv). Reproduce with `lake exe BrotliJointStudy MCBuild | cmp - Research/Data/MCBuild.csv`.
