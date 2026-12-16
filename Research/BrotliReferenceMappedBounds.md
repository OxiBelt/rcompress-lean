# Lower bounds conditional on a context map

[ContextFloor](../RCompress/Formats/Brotli/Reference/ContextFloor.lean) applies the map-free bounds to the exact shortened file, transferring the semantic hypotheses by the equivalences. Adding the known surcharge yields the new bounds. Equality also fixes the final ID, minimum prefix and charged component sizes.

The proof is valid even if the map selects a nonzero binding at context zero. Stable promotion matters because deleting a map without promoting its selected binding need not preserve the source.

[LVLowerStudy](../LVLowerStudy.lean) records the checks in [LVLower](Data/LVLower.csv). Reproduce with `lake exe LVLowerStudy | cmp - Research/Data/LVLower.csv`.
