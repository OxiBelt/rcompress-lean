# Concentrating a fixed number of stages

## Allocation problem

An issue with j substitution stages can serve 2^j consecutive
unit-distance operations when the width limit is at least 2^j.
Its gain over a single byte is G(j) = 2^j−1. Put

    B(R,S) = floor(S/R) × G(R) + G(S mod R)

for R positive. For R = 0 the only feasible stage sum is zero and
the bonus is zero. For exactly m issues and S ≤ mR stages, the
maximum byte capacity is m+B(R,S).

## Exchange proof

[StagePotential](../RCompress/Algorithms/Waves/StagePotential.lean) first proves G(i)+G(j) ≤ G(i+j). If the combined stages
exceed R, factor out the common overlap t = i+j−R and apply the
same bound to the remaining exponents. This gives

    G(i)+G(j) ≤ G(R)+G(t).

The carried remainder lemma `charge` shows that adding another
issue cannot exceed the claimed capacity formula. `ceiling`
sums this induction over an arbitrary sequence. `fill` puts as
many stages as possible into the first issue, then continues
with the remainder. `attained` proves the exact length, total
stages, per-issue bounds and capacity of that construction.
At most one issue has an intermediate positive depth.

## Checks and transfer

[WConcStudy](../WConcStudy.lean) enumerates every depth assignment for R from zero to
five and issue counts up to six. At R = 5 and six issues,
27 of 31 budgets have different best and worst capacities.
The largest difference is 66. Reproduce [WConc](Data/WConc.csv) with `lake exe WConcStudy | cmp - Research/Data/WConc.csv`.

The arithmetic plan needs a quotient and remainder at a fixed
positive R. Emitting the allocation uses m steps. No table is
needed. This proves an extremum of **capacity**, not exact
reachability for a particular byte trace. A separate argument
must establish legal cuts and saturation. The exchange assumes
an unclipped dyadic capacity. A width that clips some levels
requires a new capacity function.
