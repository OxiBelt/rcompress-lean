# Combine fee minima and lane maxima

Use (0,29) for an empty segment. Live capacities are positive
at positive width and active distance charges are in 1 through
28. The sentinel therefore cannot suppress a legal edge.
Joining two segments requires one maximum and one minimum.

[SkylineAlgebra](../RCompress/Formats/Deflate/Learned/SkylineAlgebra.lean) proves equality with folding the entire segment, as well
as the pointwise meaning of each extremum. A new lane value
above the maximum exceeds every earlier capacity. A fee below
the minimum undercuts every later charge. These strict tests
handle ties in the original weak replacement order.

[JSkyStudy](../JSkyStudy.lean) splits at each boundary and compares both orders of
summary composition with the direct fold. Reproduce [JSky](Data/JSky.csv) with
`lake exe JSkyStudy | cmp - Research/Data/JSky.csv`. Composing summaries does not authorize exchanging the
segments themselves during final emission.
