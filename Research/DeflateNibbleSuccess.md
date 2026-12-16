# Preserve all prior output and the exact byte suffix

[NibbleSuccess](../RCompress/Formats/Deflate/Coupled/NibbleSuccess.lean) proves the append invariant by induction over the grammar.
A terminal in the first half leaves the array unchanged.
A second-half terminal appends one element. Each remaining
pair uses the [lane inverse](DeflateNibbleLanes.md) and
transfers the credit reduced by two.

This contract lets a caller reuse its output array. The returned
remainder is exactly the original list of subsequent bytes. [KNReadStudy](../KNReadStudy.lean) checks both output and suffix by
value. [KNRead](Data/KNRead.csv) summarizes the two parities separately. Reproduce with `lake exe KNReadStudy | cmp - Research/Data/KNRead.csv`.
