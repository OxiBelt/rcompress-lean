# A scalar carry for direct cross-token issues

## State for a direct issue

Suppose the engine has a single width w > 0 and does no
forwarding stages. A literal can always use the next free lane.
A backreference at zero-based lane i must read before the issue
begins, so it requires i < d. Associate capacity w to a literal
and min(w,d) to a copy operand. These capacities are tests
against the lane index. They need not be nondecreasing and they
do not constrain the lanes issued **after** an operand.

[DirectCarry](../RCompress/Algorithms/Waves/DirectCarry.lean) proves `exact` against the descriptor-based `Allows`
relation, including the nonempty requirement. The `Active`
condition rules out zero distances when performing a scan.
Source legality remains a separate preflight. It implies
activity, and the converse need not hold.

Carry a count of issued waves and the occupancy of the last
already charged wave. When occupancy is strictly below the
next capacity, increment it. Otherwise open an issue at cost
one with occupancy one. Initialize occupancy to w, with zero
paid waves. This closed state ensures the first byte pays
to start a wave. A full issue and no open issue have identical
continuations. `bounded` proves occupancy always lies in [1,w]
at positive w, and `fits` proves the closed form for a free
continuation.

## Evidence and next proof obligation

[DUnitStudy](../DUnitStudy.lean) enumerates all operand words of length zero through six
over one literal and four distances, at widths one through six.
All 117,186 comparisons agree on single-issue feasibility. There
are 1,090 positive cases. Reproduce [DUnit](Data/DUnit.csv) with `lake exe DUnitStudy | cmp - Research/Data/DUnit.csv`. A local
test alone does not establish global scheduling optimality or
safe elimination of encoder labels. Those arguments need a
continuation theorem.
