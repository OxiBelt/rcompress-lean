# One array update per offered distance

## One length at a time

Use the [arithmetic key](DeflateJointBandLimit.md) as an array
index. A short cell has one exact distance price. Keep the
largest offered distance in it. The single far cell has
constant clipped capacity. Keep its nearest distance because
the fixed distance price never decreases with distance.
A short and a far entry may remain comparable across cells.
This is a covering set and need not be a minimal antichain.

[JointBuckets](../RCompress/Formats/Deflate/JointBuckets.lean) proves a full array invariant. Each occupied slot
contains a previously offered legal distance at its own key.
Every distance seen so far is dominated on price and clipped
capacity by its current representative. An update preserves
these properties because either old or new is selected and
both are covered. One pass over D offers uses D keyed
updates, plus initialization and emission over farKey(w)+1
cells. The list in this prototype retains the inputs.
A production implementation can stream the distances.

## Assumptions and tests

The array comparison concerns fixed distance cost and clipped
first capacity. Transfer dominance also needs [the saturation
condition](DeflateJointSaturation.md). Retain the general
test below that limit. Do not feed an unsupported distance
from a different format into this fixed alphabet.

[FBucketStudy](../FBucketStudy.lean) checks fifteen widths on six lists, including all
32,768 distances, sparse classes, repeated entries and empty
input. 509,460 original occurrences yield 198 representatives.
Each case also checks that reverse order and duplicate offers
give the same representatives. Reproduce [FBucket](Data/FBucket.csv) with `lake exe FBucketStudy | cmp - Research/Data/FBucket.csv`.
