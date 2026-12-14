# When can two streams exchange the same dictionary bytes?

A [per-stream exchange](BrotliTrade.md) sometimes requires
a window increase of exactly c bytes to preserve static
references after shortening the common dictionary by c.
Consider c positive. Old and new window exponents i and j
must satisfy

```text
2^i + c = 2^j.
```

The subtracted 16 bytes in the window definition cancel.
This equation can have only one pair of endpoints.
Since j exceeds i, half the new power is at most c and the
new power itself exceeds c. Recover the upper exponent as
`floor(log₂ c) + 1`. Subtract c from that power and take
another integer logarithm to recover the lower exponent.
[PowerGap](../RCompress/Cost/PowerGap.lean) proves the
inverse and disjointness theorem. When testing a *given*
lower exponent, compare its power plus c to the recovered
upper power. A nonpower difference cannot pass.

## Intersection

[GapAnchor](../RCompress/Cost/GapAnchor.lean) uses three
cases for positive cuts.

- No exact-increase requirement, admitting every cut
- A single required original exponent
- Incompatible requirements, admitting no positive cut

Merging two different required exponents gives the last
case. Repeated requirements do not affect the result.
The operation is associative, commutative and idempotent.
These states apply only where exact increase is required.
The final feasible cut for some streams can permit
rounding. A rule rejecting *every* common positive cut
between different initial exponents would miss that case.

[GapMinimum](../RCompress/Cost/GapMinimum.lean) gives a
dense numbering of the 52 possible lower exponents 10
through 61 and the two special cases. It proves six bits
sufficient and five insufficient for any representation
preserving these decisions. A cut of one distinguishes
unrestricted acceptance from each exponent. The first
positive gap for i, equal to 2^i, distinguishes it from
all other required exponents and from an empty set.
Even a test domain limited to positive cuts through 2^61
suffices for the lower bound.

## Bounded search

For a fixed i and upper cut N, [GapList](../RCompress/Cost/GapList.lean)
derives the largest possible j as `floor(log₂(2^i+N))`.
Subtract 2^i from this last power for the largest admissible
cut, or zero if there are none. Enumerating exponents between
the two endpoints gives the strictly increasing list of all
positive choices. The cost is one logarithm and constant work
per returned entry, independent of the number of original
declarations. For a stream policy cap L first bound N by
`2^L−2^i`. The arithmetic proofs use naturals.

## Evidence

Run `lake exe BAnchorStudy` to compare the
[52 intervals](Data/BAnchor.csv) with explicit window
subtraction. There are 1,378 distinct positive gaps
and 4,134 endpoint and neighbor caps. All 54 states have
distinct response vectors. The harness checks every ordered
pair of states against every legal positive gap, for
4,018,248 intersection tests. These are address-planning
operations. No dictionary contents or decode speeds enter
this experiment.
