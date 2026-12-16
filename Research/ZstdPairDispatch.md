# Recognize the codebook once and reuse the dispatch

[StreamDispatch](../RCompress/Formats/Zstd/Huffman/Pairs/StreamDispatch.lean) derives the candidate origin from the length of the width sequence, then checks the depth and the full width sequence. Checking only depth or the final symbol would be insufficient. The equality proof eliminates the book record's proof fields and compares its computational contents.

A port can cache the resulting dispatch next to an installed book. Repeat the recognition when the tree changes. Other books retain the existing general reader. A validator can share the same recognition result while skipping the actual pair expansion on supported books.

[KLRouteStudy](../KLRouteStudy.lean) records both successful and rejected paths in [KLRoute](Data/KLRoute.csv). Reproduce with `lake exe KLRouteStudy | cmp - Research/Data/KLRoute.csv`.
