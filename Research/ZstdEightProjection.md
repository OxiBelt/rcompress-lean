# Replace a method uniformly over all origins

[MenuCertificate](../RCompress/Formats/Zstd/Huffman/Reduction/MenuCertificate.lean) defines projection using only the method's accuracy, signed first two counts, remaining mass and number of reservations. If that method has a legal spelling at an origin, its projection is in the reduced list and has a spelling no longer there.

A different cheaper method per origin would suffice to search for a best single header, but could multiply the method count in a covering menu. The origin-independent projection avoids this failure. A method with no useful spelling need not be assigned any coverage obligations.

[KOReduceStudy](../KOReduceStudy.lean) compares prices and count lengths for direct, sparse and dense examples in [KOReduce](Data/KOReduce.csv). Reproduce with `lake exe KOReduceStudy | cmp - Research/Data/KOReduce.csv`.
