# Fold adjacent equal-distance copies

## Concatenate copies, including overlap

Suppose one copy at distance d produces A and the next
copy at d uses the extended history to produce B. The
[copy append theorem](../RCompress/Pipeline/Waves.lean)
gives the same byte relation for the single output A
followed by B. Overlap is permitted on either side of
the old boundary.

[MergeCopies](../RCompress/Formats/Zstd/Reverse/MergeCopies.lean) defines a right fold with one comparison against
the already folded head. The independent relation can
either preserve a head or join it with the leading
copy of the transformed suffix. Each relation step
preserves expansion when the full output length is
bounded by the maximum match length. Every merged
length fits since it is part of that output.

## A format boundary that matters

In the modeled Zstandard block the 131,072-byte limit
suffices. For DEFLATE a literal zero followed by two
distance-one copies of lengths 256 and 3 is legal.
The merged length 259 is illegal. The kernel checks
both results on the same 260-byte output.

[UCopyStudy](../UCopyStudy.lean) sweeps eight periods, four repetition counts
and eight individual lengths. Every original parse
is legal under both formats. All Zstandard rewrites
work, and 96 DEFLATE rewrites fail. Reproduce [UCopy](Data/UCopy.csv)
with `lake exe UCopyStudy | cmp - Research/Data/UCopy.csv`. A shared implementation must check the
active format's length cap. The fold performs linear
token work and retains its output list in this model.
