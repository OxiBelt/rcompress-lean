# Measure all retained built-in projection keys

[BuiltinWork](../RCompress/Formats/Shared/Search/Share/BuiltinWork.lean) sums the verified footprint of each compiled projection directory. The uniform word bound charges at most W·n bytes for each active family. Uses of the same projection can share the same immutable result. The entries are counted after different words projecting to the same key have merged.

[LYResultStudy](../Experiments/LYResultStudy.lean) constructs the actual directories, multiplies their measured contents by active user counts for the unshared comparison and checks the aggregate in [LYResult](Data/LYResult.csv). It fixes every live class to projection search. The retained string difference is 12,271,315 bytes over the 21 lengths. This is a logical payload count and excludes hash slack, phases, indices, closures and transient construction space. Reproduce with `lake exe BrotliSharingStudy LYResult | cmp - Research/Data/LYResult.csv`.
