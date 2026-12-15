# The exact row horizon of a candidate graph

## Compute the live displacement

For a given starting position, scan the remaining positions.
Each live position contributes a literal of length one. For
each candidate span consider only its upper endpoint. The
maximum of these values, or zero on empty input, is the
minimum sufficient age range under the [ring contract](DirectRing.md).

`active` in [GraphHorizon](../RCompress/Algorithms/Waves/GraphHorizon.lean) proves every emitted span contains its
upper endpoint. `spot` proves equality with the edge-wise
bound, and `sharp` characterizes the full horizon by both
implications. This is exact for storing all age displacements
in a contiguous range. It is not a lower bound for a policy
that proves some edges redundant or uses a different layout.

## Tradeoff and controls

Identifying the horizon first can duplicate match discovery.
The retained span list could instead be reused at an additional
storage cost. On a uniform large match the actual and maximum
lengths can coincide. Otherwise the reduction in row slots
may be material. Apply per-workload accounting to the label
density and lifetime before adopting a prepass.

[PHorizonStudy](../PHorizonStudy.lean) compares 35 graphs against maxima over every expanded
edge. Across 1,980 live positions, the prepass examines 2,789
visited candidates and 2,197 successful match spans against
41,818 individual edges. The default slots total 1,980 and
the exact horizons total 621. The reduction is strict in
22 cases. Deliberately using one fewer slot where possible
changes the returned witness list in 27 cases. Equal answers
in other cases do not justify dropping a slot for all inputs.
Reproduce [PHorizon](Data/PHorizon.csv) with `lake exe PHorizonStudy | cmp - Research/Data/PHorizon.csv`.
