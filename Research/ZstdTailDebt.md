# Counting the cost of reserved cells

[ReservedCounts](../RCompress/Formats/Zstd/Huffman/Reduction/ReservedCounts.lean) defines D(0)=0 and D(r+1)=charge(r+1,−1)+D(r). A zero run changes neither mass nor reservation count. Reserved cells are placed separately in the spread, so this count is relevant even when the corresponding symbols are never encoded.

Use D as a lower bound candidate for any suffix with r reserved cells. When no other mass remains, the all-reserved list witnesses this charge exactly. Inserting holes in the experiment never lowers the cost.

[KOCountStudy](../KOCountStudy.lean) reports bit lengths and physical reservation counts in [KOCount](Data/KOCount.csv). Reproduce with `lake exe KOCountStudy | cmp - Research/Data/KOCount.csv`.
