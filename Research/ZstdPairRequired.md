# Ten independently falsifiable byte positions

[TenProbes](../RCompress/Formats/Zstd/Huffman/Pairs/TenProbes.lean) expresses each local condition as a predicate on the byte index and value. A jump byte has a single expected value. A marker permits one or sixteen values. Zero rejects every marker. For a jump expecting zero use a distinct byte, since blindly zeroing the whole table is not a per-position counterexample.

Independence follows from disjoint positions. Altering a required byte cannot change the predicted indices, which depend only on the declared count. This supplies a counterexample even for a validator that chooses its next probe after seeing the earlier values.

[KLTouchStudy](../KLTouchStudy.lean) counts all admissible and rejecting values in [KLTouch](Data/KLTouch.csv). Reproduce with `lake exe KLTouchStudy | cmp - Research/Data/KLTouch.csv`.
