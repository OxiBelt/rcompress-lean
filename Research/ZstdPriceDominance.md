# Lift incoming price comparisons through the graph

## From local algebra to graph steps

A viable row fixes its delayed state by the [row alignment
invariant](ZstdResidualSpace.md). The existing bit-path
validity proof supplies a valid entropy class after resolving
at zero. With a legal predecessor, the graph gives positive
progress, a bounded source interval and a representable
sequence for each pending count through the new position.

[PriceDominance](../RCompress/Formats/Zstd/Joint/PriceDominance.lean) lifts the [literal shift](ZstdPriceShift.md) and
[copy transition](ZstdPricePrepend.md) to all admitted
points of the earlier box. For a literal, the old total
and adjacent counts are both one larger. For a match
the old adjacent count is zero and the old future sequence
count is one larger. The match consumes at least three
positions, so the older bound admits it.

## Sampled transfers

[ZPriorStudy](../ZPriorStudy.lean) tries the first six available labels per successor
and every admitted predecessor on three sources and two
widths. Of 2,777 ordered transfers tested, 1,453 satisfy
the prior price relation. All 834 literal and 619 copy
extensions preserve it. In 686 transfers the original keys
differ. Reproduce [ZPrior](Data/ZPrior.csv) with `lake exe ZPriorStudy | cmp - Research/Data/ZPrior.csv`.

This simulation applies to the same predecessor token on
both paths. Substituting a different token first requires
the independent offset-coverage argument. Decoder feasibility
and issue pricing are additional conditions.
