# An associative algebra of packed transitions

[TableComposition](../RCompress/Formats/Brotli/Segmentation/TableComposition.lean) derives a compositional summary for a chunk of requested widths. Each output digit requires two indexed reads and bounded packing in a simple table model. Associativity licenses parenthesization changes and parallel prefix scans. It does not license permuting chunks.

[MBComposeStudy](../Experiments/MBComposeStudy.lean) also tests arbitrary tables that need not occur during an actual walk. Commutation is a useful negative control for implementations that reverse the order of shuffle composition. See [MBCompose](Data/MBCompose.csv) for counts. Reproduce with `lake exe BrotliCountersStudy MBCompose | cmp - Research/Data/MBCompose.csv`.
