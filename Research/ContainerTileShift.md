# An exact division-free capacity query

The [exact quotient](ContainerTileExact.md) has a
large fixed divisor. A direct alternative for unsigned
machines with good wide multiply support follows.
Reject the top extent bit, then return zero for n < 4.
For the remaining inputs use the following operations.
Here hi means the upper 64 bits of a 128-bit value.

    u = 10922590971060278126 n
    v = 11554711038801587723 n
    r = hi(u − 11439510227831060760)
    w = hi(v + r − 742732296598870393)

The products u and v are independent. Only their
combination depends on the carry. [TileShift](../RCompress/Formats/Container/TileShift.lean) proves the
first subtraction is nonnegative, r fits 63 bits,
the sum before the second subtraction is below 2^127,
and that subtraction is nonnegative. `shift_eq`
covers both successful calculations and all refusals.

## Synthesis

Write the rational floor as (a n − d)/b before
rounding. Search for X,Y at scale S = 2^r such that

    0 ≤ b(X n − Y) − S(a n − d) < S.

The rational value has fractional steps of 1/b.
An upward perturbation strictly below one such step
preserves the floor. The constraints are affine, so
testing endpoint extents suffices for this search.
At each scale try the adjacent integral slopes about
a S/b and round the admissible offset. Of the scales
64 through 128 the first hit is 124. Choosing 128
allows two whole-word high extractions. Split X and
Y at 64 bits. Integer translation commutes with
floor, giving the two-stage expression above.
The Lean proof directly verifies the selected expression.

## Cost and evidence

Compared with a wide product, subtraction and division,
the new path exchanges the division for a second
product, a carry addition, a subtraction and high-half
accesses. Register pressure and the availability of
full-width products matter. Neither implementation
was timed.

[TShiftStudy](../TShiftStudy.lean) rediscovers the coefficients and compares
the two guarded implementations on 139,697 inputs.
The carry reaches 63 bits. The test checks that
intermediate as well as the final width. Replay
[TShift](Data/TShift.csv) with `lake exe TShiftStudy | cmp - Research/Data/TShift.csv`.
