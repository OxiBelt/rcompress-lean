# A streaming minimum with a method witness

[SweepMinimum](../RCompress/Formats/Zstd/Huffman/Reduction/SweepMinimum.lean) treats an empty offer as no update. A finite price replaces a missing winner. A price less than or equal to the stored price replaces that winner in a right fold. The resulting tie rule favors an earlier method. The proof guarantees minimum value and a valid method. The study additionally checks the particular tied choice.

For a left-to-right implementation, change the replacement test to strict improvement to preserve the original tie order. Keep the winning method identifier together with its price. Serializing every transient winner would waste work.

[KOBidsStudy](../KOBidsStudy.lean) compares the returned methods and prices in [KOBids](Data/KOBids.csv). Reproduce with `lake exe KOBidsStudy | cmp - Research/Data/KOBids.csv`.
