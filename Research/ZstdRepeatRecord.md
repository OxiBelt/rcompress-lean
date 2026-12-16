# A 53-bit canonical requirement

## Avoid paying an extra bit for a contradiction

Use zero for a free coordinate and the distance itself
otherwise. The [domain preservation theorem](ZstdRepeatFields.md)
permits this convention for strictly positive distances
through 131,071. Place the three fields above the low two
link bits. Assign zero to the first-pair swap.
The all-free triple with this swap is [redundant](ZstdCanonicalLinks.md),
so a normalized nonempty record cannot produce word zero.

[RepeatRecord](../RCompress/Formats/Zstd/Reverse/RepeatRecord.lean) proves the exact inverse to the normalized record,
its full two-status semantics and semantic equality by
packed comparison. The 53 bits cover this component only.
An implementation using a wider history limit, dictionary
policy or an unverified numeric sentinel must revisit the
field assumptions. A temporary deriving the predecessor
may need a wider intermediate.

## Controls

[YRecordStudy](../YRecordStudy.lean) runs 2,197 triples for each tag, covering small
values, byte boundaries and the two largest legal field
values. Every sampled nonempty record avoids zero and
round-trips. The predecessor tag with three maximum fields
reaches 2⁵³−1. Reproduce [YRecord](Data/YRecord.csv) with `lake exe YRecordStudy | cmp - Research/Data/YRecord.csv`. Distinct counts
are per input tag. Normalization can merge different
input tags across the groups.
