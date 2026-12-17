# Recover the complete original header

[ParsedEnvelope](../RCompress/Formats/Zstd/Catalogue/Relabel/ParsedEnvelope.lean) parses magic, descriptor, optional window, variable ID and optional content size using independent little-endian field laws. The semantic header alone would lose unnecessary field widths chosen by an earlier sender. The returned tail begins immediately after the last header field and can contain arbitrary bytes.

[NIReadStudy](../Experiments/NIReadStudy.lean) checks all 256 descriptor values with zero through twenty subsequent bytes in [NIRead](Data/NIRead.csv). It reconstructs the original header and tail exactly on success. A complete header by itself says nothing about the validity of the remaining blocks. Reproduce with `lake exe RelabelHeaderStudy NIRead | cmp - Research/Data/NIRead.csv`.
