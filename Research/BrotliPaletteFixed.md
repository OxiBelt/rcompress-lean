# One UInt64 per distinct mask

[PaletteRead](../RCompress/Formats/Brotli/Snapshots/PaletteRead.lean) reads an ordinal from the label directory, then performs one dependent lookup in the UInt64 support table. A missing index ends the query. At cap 16 the ordinal needs at most four bits. The exact extraction charge depends on its bit offset, which cycles every eight entries or less.

Zero-width entries need no label load. Widths one, two and four align within a byte. Width three straddles at residues two and five, as checked exhaustively over widths and residues in the kernel. These byte spans assume a byte-aligned row start and charge no cache hierarchy or machine-load granularity.

[MKFixStudy](../Experiments/MKFixStudy.lean) replays every built-in word against its original stamp in [MKFix](Data/MKFix.csv). The label-byte sum is 15,776 for a full pass. A fixed table access adds one logical word read per hit. Reproduce with `lake exe PaletteLayoutsStudy MKFix | cmp - Research/Data/MKFix.csv`.
