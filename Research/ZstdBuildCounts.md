# Building the small count table in place by dependency order

The [interval layout](ZstdCountSlices.md) removes unreachable
entries but originally used a 52,020,000-bit rectangular table
during construction. Here the sources for each write are confined
to the target layout and the two arithmetic rows.

## Key identity

At level j with p parents and remaining budget b, the last child
is `m=min(b,2p)`. The price stored before m omits exactly one
interval. The total is therefore that price **plus the full count
below m**. Recur only on this last child, replacing (p,b) with
(m,b−m) and advancing the level. If m is zero the remaining
continuation is unique. The same holds beyond the last decision.
[LastInterval](../RCompress/Prefix/LastInterval.lean) proves
this using the exact population recurrence.

Build levels 7 through 0 in descending order. Levels 8 and 9
are already available by the terminal formulas. Inside a level
process offered populations x in increasing order from two.
For each budget b in its interval, start with the previous
price at x−1. This is one at x=2. Add the full count below
x−1 with remaining budget b−(x−1), obtained by the identity
above. Every child lookup lies in the valid region of a later
level. The previous band is available because any prefix
offering x can also offer x−1.

[GrowBand](../RCompress/Prefix/GrowBand.lean) proves the growing
row invariant, including the natural shift of the lower budget
endpoint between bands. [GrowTable](../RCompress/Prefix/GrowTable.lean)
proves the entire table equal to the rectangular projection for
either supported family. `Slice.direct B w 8` builds it without
invoking the large cache. `Slice.correct` supplies the exact
oracle required by rank and inverse.

## Accounting

If p>0 and the chain has not ended, t unconstrained doublings
would spend `2p(2^t−1)`. For r levels left the number of
later-row queries is at most t **iff** r≤t, p=0 or that
expenditure covers b.
[GrowthBill](../RCompress/Cost/GrowthBill.lean) proves the
stopping rule and the charged evaluation equivalence. For a
whole band, transpose the summation. At chain step t exactly
the budget suffix with residual above the expenditure threshold
makes another query. [GrowTotals](../RCompress/Cost/GrowTotals.lean)
proves the transposition and both numerical totals in the kernel.

| Cost under the logical lookup model | All books | Direct weights |
| --- | ---: | ---: |
| Nonempty bands | 373 | 245 |
| Target writes | 25,615 | 9,870 |
| Same-level previous reads | 25,143 | 9,526 |
| Later queries including arithmetic answers | 46,847 | 17,966 |
| Coarse upper bound on later queries | 64,334 | 28,940 |
| Longest observed query chain | 7 | 6 |

These counts exclude directory setup, computing index ranges,
loop control, allocation and path-independent constants. A
future implementation can preassign each band a disjoint
destination and fill one cell at a time. The source and target
live ranges justify reusing the final table for setup. The
Lean implementation uses persistent arrays. No bound on
runtime heap peaks or actual memory bus traffic follows.
Independent cells within one band share the previous band
but may execute in parallel once its construction finishes.

## Reproduction and selection

`lake exe ZGrowStudy` regenerates the [per-level
census](Data/ZGrow.csv), compares every stored value against
the rectangular construction, checks each chain endpoint
and compares the two summation orders. The harness uses both
tables for comparison. The direct builder itself uses only
the smaller one. A full rectangular cache remains useful as
a research oracle for arbitrary out-of-profile states.
For a producer using only legal states, constructing the
interval table removes that dependency.
