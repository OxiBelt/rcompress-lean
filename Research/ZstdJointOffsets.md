# Pruning explicit offsets in the predefined profile

## The profile-specific comparison

For distance d, the explicit offset value is d+3. Define
P(d)=⌊log₂(d+3)⌋. On the last sequence this is the entire
variable offset charge. Elsewhere add the appropriate default
offset update width. Under [the predefined table](../RCompress/Algorithms/OffsetPrice.lean)
that width can decrease by at most one when P strictly
increases. Equal P gives the same width. Hence the sum is
nondecreasing in P and the comparison by P is sufficient.
It is necessary for universal simulation because the last
sequence witnesses P directly.

[ExplicitOffers](../RCompress/Formats/Zstd/Joint/ExplicitOffers.lean) also proves that the retained pending state is
independent of actual distance at fixed match length.
Use the [fixed-charge span filter](DirectSpanFilter.md)
with a proxy price P for the comparison only. Transfer
each such replacement back to actual sequence pricing
and the direct profile. Equal-length copies and literals
cannot collide because copies have length at least three.

## Limits and controls

This does not say that a nearer offset always dominates on
joint execution. The scheduling comparison is still required.
It also excludes choosing aliases from live repeat histories
or changing the offset table. A different table can have
different update widths and last-state dependencies.

[ZOfferStudy](../ZOfferStudy.lean) exercises 45 graphs. It checks the retained results
against the full search and replays all 72 selected labels.
There are 3,453 unfiltered and 2,411 retained edge occurrences.
No tie witness changed on this grid. Reproduce [ZOffer](Data/ZOffer.csv) with
`lake exe ZOfferStudy | cmp - Research/Data/ZOffer.csv`. These are small graph controls. Larger measurements
need an improved state comparison.
