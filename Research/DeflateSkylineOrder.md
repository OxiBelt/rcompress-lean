# Test dominance from a single direction

The [compact key](DeflateLearnedAntichain.md) is monotone when
both fee and capped distance increase. If the second candidate
has a strictly greater key, the two coordinates cannot both
decrease. Thus having the larger capped distance suffices to
establish that the earlier candidate is no more expensive.
The symmetric argument for the later candidate needs only a
fee comparison.

[SkylineOrder](../RCompress/Formats/Deflate/Learned/SkylineOrder.lean) also characterizes incomparability by strict increase in
both coordinates. The argument requires distinct keys. Collisions
need a local representative selection first. [JBothWaysStudy](../JBothWaysStudy.lean) checks both
directions independently at band endpoints. Reproduce [JBothWays](Data/JBothWays.csv)
with `lake exe JBothWaysStudy | cmp - Research/Data/JBothWays.csv`.

The directional law permits one prefix maximum of capped distance
and one suffix minimum of price. It is derived from the specific
key order. Sorting representatives by input occurrence would
invalidate this transformation.
