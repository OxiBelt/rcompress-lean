# At most five distinct successor states

[ClippedEdges](../RCompress/Formats/Brotli/Snapshots/ClippedEdges.lean) applies both counter updates to one joint byte class. When only one operation starts, the other coordinate is forced. When neither starts, the transition ignores both tags. When both start, only the five paired requests from the shared byte alphabet can occur. Clip the resulting counters to the number of suffix bytes and keep the first occurrence of each pair.

The order affects later rank assignments. Use the same five-class order in both directions and deduplicate after clipping. With both counters free and one byte remaining after the current position, five raw requests yield only three distinct successors. With no bytes left only one survives.

[MIEdgeStudy](../Experiments/MIEdgeStudy.lean) independently computes both unit lengths for all 256 bytes and every physical arrival. The transition and clipped set sizes appear separately in [MIEdge](Data/MIEdge.csv). Reproduce with `lake exe MaskLanguageStudy MIEdge | cmp - Research/Data/MIEdge.csv`.
