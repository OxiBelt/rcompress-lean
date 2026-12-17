# Replace repeated linear routing by indexed lookup

[CompiledLabels](../RCompress/Formats/Zstd/Catalogue/Allocation/CompiledLabels.lean) inserts paired items in reverse construction order so the first occurrence has the same priority as the direct specification. The route defaults to its input when the key is missing. Composing the two compiled maps preserves the original best assignment exactly. The proof includes mismatched list lengths for the representation, while optimization requires enough distinct offers.

[NJCompileStudy](../Experiments/NJCompileStudy.lean) isolates construction and lookup in [NJCompile](Data/NJCompile.csv). Table size counts logical bindings, excluding balancing and capacity overhead. The executable reference is recursive and may require a different construction schedule for very large pools. The proof leaves the optimizer's observable result fixed. Reproduce with `lake exe AllocationCostStudy NJCompile | cmp - Research/Data/NJCompile.csv`.
