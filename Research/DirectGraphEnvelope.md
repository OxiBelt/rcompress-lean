# Two capacity tests for match substitution

## Compare effective capacities

For a fixed direct width and history limit let D denote the
first-period capacity and K the steady capacity from
[the whole-copy transfer](DirectPeriodJump.md). When replacing
one distance by another at the same length n it suffices to
increase D weakly and increase min(n,K) weakly. This ensures
at least as many free incoming bytes and no higher charged
quotient. At equal quotient the remainder is no larger.
`send_order` and `Reaches.profile` in [GraphEnvelope](../RCompress/Algorithms/Waves/GraphEnvelope.lean) prove this for
every incoming occupancy and compatible suffix. Preserve the
coding price and state separately before dropping an edge.

At cap ≥ 2w−2 every positive distance has K=w. Then a larger
distance weakly improves D. At a smaller cap the rounded
multiple can decrease. At width and cap eight, the distance-four
copy gets K=8 and distance five gets K=5. An isolated eight-byte
copy favours four. With initial occupancy one and four following
literals, the eight-byte match favours five. `nonmonotone`
and `reversal` check both behaviours.

## Exhaustive carry comparison

[PEnvelopeStudy](../PEnvelopeStudy.lean) compares all incoming occupancies at eleven widths
and four cap controls. In 185,220 directed cases, 126,521 pass
the sufficient condition. No accepted pair loses. Full
comparison finds 421 extra valid directions, 1,117 failures
of unconditional farther-distance preference and 57,161 of
unconditional nearer-distance preference. Reproduce [PEnvelope](Data/PEnvelope.csv)
with `lake exe PEnvelopeStudy | cmp - Research/Data/PEnvelope.csv`. Equal-price alternatives are particularly useful
targets. Computing the test after constructing all continuation
labels would forfeit much of the potential saving.
