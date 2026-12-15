# Bounding rank width with one finite certificate

The [exact count](ContainerTileCounting.md) eventually
outgrows even wide arithmetic. Computing all counts
through the requested extent also makes a poor admission
test when the extent is large. [TileDensity](../RCompress/Formats/Container/TileDensity.lean) generalizes one
finite comparison to all sizes without logarithms of
real numbers.

## Count a rectangle in two orders

At fixed m, the sequences A(m+n) and A(n) satisfy the
same positive recurrence in n. At the first four indices
the shifted values lie between A(m) and A(m+3), while
the unshifted values are one. Induction propagates this
sandwich. Consequently

    A(m)^k ≤ A(mk) ≤ A(m+3)^k.

Take a positive stride q and certify
2^L ≤ A(q) and A(q+3) ≤ 2^H. For n ≥ 3, use
m = q and k = n−3 for a lower bound on A(q(n−3)).
In the transposed order the same count is bounded
above by A(n)^q. For the upper bound compare A(n)^q
with A(nq) and use the other order again. For w(n)
the least width of the rank field, this gives

    L max(n−3,0) ≤ q w(n) < H n + q.

`checkpoint` gives necessary and sufficient **one-sided**
tests for the restricted family under `Room`. A width
below the lower bound cannot work. A width at least
the rounded-up upper bound suffices. Inside the gap
either answer is possible. The extent must be known.

## Use and limits

At q = 1,024 the kernel checks L = 640 and H = 643.
A port can use constant-many checked integer operations
after storing this certificate, widening products before
division. Do not extrapolate the format past its
serialization limits. The underlying combinatorial
bound holds for all naturals.

[TDensityStudy](../TDensityStudy.lean) varies the stride from one to 8,192. Over 265
sizes, including 8,192, the 1,024 certificate can
overestimate by 13 bits and underestimate with its
lower bound by 12 bits. At stride 8,192 both errors
peak at two bits on these cases. The rate gap still
accumulates on longer inputs, motivating an inexpensive
way to verify much larger strides.

Replay [TDensity](Data/TDensity.csv) with `lake exe TDensityStudy | cmp - Research/Data/TDensity.csv`.
