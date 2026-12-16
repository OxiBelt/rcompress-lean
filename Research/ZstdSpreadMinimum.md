# An unrestricted description minimum for binary weights

[BinaryMinimum](../RCompress/Formats/Zstd/Huffman/Reduction/BinaryMinimum.lean) uses the replacement theorem for a normalized competitor and keeps direct competitors as they are. A successful reduced search is therefore shortest over the full weight grammar. The word containing one forces a live second count. The explicit weights of a given complete book are unique, which lifts the result to every spelling of the book.

This optimum includes arbitrary allowed count runs, unused symbols, unused nibbles, terminal pairs and both accuracies. It fixes the book and the modeled grammar. It does not optimize symbol assignment or LZ parsing. The proof uses no numerical assumption about the eventual winner.

[KOMinStudy](../KOMinStudy.lean) records exact header bytes and comparisons with the two-slot writer in [KOMin](Data/KOMin.csv). Reproduce with `lake exe KOMinStudy | cmp - Research/Data/KOMin.csv`.
