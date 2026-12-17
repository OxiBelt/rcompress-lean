# Sharp storage for dictionary-conditioned labels

[LabelMinimum](../RCompress/Formats/Brotli/Snapshots/LabelMinimum.lean) permits a different label for each word position. The decoder knows the row's table and length but receives neither the position nor the payload. Packing the returned masks back into a stamp shows that the decoder's image must cover every required stamp. Conversely dense ranks and table lookup return the required masks by the earlier readback theorem.

The result is about a uniform per-word label width. An implementation can exploit position, use variable-width pages or consult the payload to change the information available. The cost of the support itself is additional. The optimum can differ for separate label groups within one row.

[MKBitsStudy](../Experiments/MKBitsStudy.lean) compares the computed width with actual packing, recovers the words in both orders and counts excess aliases when one bit is removed. The zero- and one-entry cases in [MKBits](Data/MKBits.csv) exercise the zero-width convention. Reproduce with `lake exe PaletteDiscoveryStudy MKBits | cmp - Research/Data/MKBits.csv`.
