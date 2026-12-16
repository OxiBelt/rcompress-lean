# A forward physical scan with a descending destination

[ForwardRead](../RCompress/Formats/Zstd/Huffman/Pairs/ForwardRead.lean) uses the outstanding symbol count as fuel. With at least two symbols remaining, consume one physical byte. Prepend the restored high and low nibbles to the existing result in that order. Reduce the count by two. The residual count of zero or one determines the only admissible final shape.

The inductive invariant includes a destination suffix. This permits a caller to treat a bounded output slice as already followed by data. In a future array version use descending addresses and check space before writing. Physical reads are sequential, but the first logical symbol arrives at the end of the stream.

[KLReadStudy](../KLReadStudy.lean) checks both contexts in [KLRead](Data/KLRead.csv). Reproduce with `lake exe KLReadStudy | cmp - Research/Data/KLRead.csv`.
