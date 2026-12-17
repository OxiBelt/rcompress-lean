# Separate frontiers for retained bytes and three lookup charges

[LayoutPrices](../RCompress/Formats/Brotli/Snapshots/LayoutPrices.lean) compares retained payload bytes, logical query probes, bytes touched and field extractions. A contiguous field window counts as one logical probe whatever its byte span. A UInt64 access counts as one probe and eight bytes. A nonzero-width index or packed representative adds one extraction. For ordinal restoration charge each accessed weight separately. Add 2,976 bytes when this workload must provision its own weight board.

The query model applies to live indices. It excludes construction, classification, allocation metadata, application of the actual edits and further instruction-level costs. In particular the comparison does not attempt to price branch behavior or latency. The setup studies should be consulted independently for one-shot sources.

[MKTradeStudy](../Experiments/MKTradeStudy.lean) evaluates each of the 21 built-in rows with and without a shared board. Patterns 0 through 3 are no queries, a complete traversal, 128 repetitions of index zero and a 128-entry strided trace. Method IDs 0 through 3 mean raw, ranked, fixed palette and packed palette. Every result in [MKTrade](Data/MKTrade.csv) retains its workload identity. Reproduce with `lake exe PaletteLayoutsStudy MKTrade | cmp - Research/Data/MKTrade.csv`.
