# Four encodings under one cache interface

[FallbackFamily](../RCompress/Formats/Brotli/Snapshots/FallbackFamily.lean) supports a raw UInt64 array, the universal ordinal scheme, a local label table with fixed mask representatives and a local table with packed representatives. The first two do not require a small distinct set. Both palette options use the bounded online builder and retain raw masks on overflow.

Capacity alone does not ensure a space win. In the 128-distinct, 31-byte workload the raw array occupied 1,024 bytes, ordinal fields occupied 672 excluding weights, and the two palettes took 1,136 and 1,104. Moving from cap 127 to 128 enabled a more expensive layout. A later byte guard fixes that failure while preserving the tests.

[MKModeStudy](../Experiments/MKModeStudy.lean) checks empty, highly repeated and diverse sources at partial and sufficient caps in [MKMode](Data/MKMode.csv). The input layout here uses flat quartet classification. The row interface itself is parameterized by that classifier. Reproduce with `lake exe PaletteLayoutsStudy MKMode | cmp - Research/Data/MKMode.csv`.
