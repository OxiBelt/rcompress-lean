# A tight thirteen-bit bound for both walkers

[PairedLowerBound](../RCompress/Formats/Brotli/Segmentation/PairedLowerBound.lean) maps every hypothetical saved message to the table reconstructed from its answers. The exact census bounds the image of that map. The same lower bound holds when the consumer is supplied with one preceding byte and starts at a fresh boundary.

This model requires full, exact outgoing-counter semantics after either operation is selected. It permits arbitrary computation and assumes the discarded input cannot be reread. It does not claim a lower bound on messages for only a known operation or only a fixed incoming state.

[MCBitsStudy](../Experiments/MCBitsStudy.lean) records the checks in [MCBits](Data/MCBits.csv). Reproduce with `lake exe BrotliPhasesStudy MCBits | cmp - Research/Data/MCBits.csv`.
