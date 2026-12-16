# Decoding with three predicted cuts

[LaneDecoder](../RCompress/Formats/Zstd/Huffman/Pairs/LaneDecoder.lean) checks the corrected lower size bound, the field width, the full entropy region length and all six jump bytes before slicing. After the check, three cuts at the predicted width and the residual slice give precise decoder inputs. Each uses its own expected output count.

The experiment includes truncation, extension and individual bit flips. Many interior changes are valid literal substitutions. A negative test that expected every mutation to fail would misclassify them. An enclosing checksum may distinguish such changes.

[KLFourStudy](../KLFourStudy.lean) records the two outcome counts for each group in [KLFour](Data/KLFour.csv). Reproduce with `lake exe KLFourStudy | cmp - Research/Data/KLFour.csv`.
