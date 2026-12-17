# Seven possible arrivals

[AllArrivals](../RCompress/Formats/Brotli/Segmentation/AllArrivals.lean) defines a row as a little-endian four-bit mask. With q continuation bytes still pending, its first q positions are false and the next is true. A selector can therefore choose one of three Ferment rows or four Shift rows after the prefix scan finishes. Shift parameters influence edited bytes but never start positions. The theorem holds for arbitrary natural parameters.

The direct representation costs 28 bits per quartet before storing the outgoing counters. It lets a later worker select a nibble by operation and incoming counter without replaying the first three bytes. In a packed port, q must already be in the width-specific state space.

[MFShapeStudy](../Experiments/MFShapeStudy.lean) checks scalar marks and the forced prefix on all legal arrivals at Ferment, Shift zero and Shift 32768. The rows of [MFShape](Data/MFShape.csv) include the total number of marked leaders and distinct nibbles. Reproduce with `lake exe BrotliTilesStudy MFShape | cmp - Research/Data/MFShape.csv`.
