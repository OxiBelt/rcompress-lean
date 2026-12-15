# Outward rounding for binary count jumps

An [exact jump](ContainerTileDoubling.md) uses only
four coefficients, but a coefficient can have as many
bits as the desired checkpoint. [TileRounding](../RCompress/Formats/Container/TileRounding.lean) maintains two
four-coefficient rows and a shared exponent e. Their
values on the counting sequence, multiplied by 2^e,
bracket A(n+k) for **every** k. Bounding the action
at zero alone would not justify the next composition.

## Normalized interval

Read the extent in binary. Squaring a nonnegative row
applies its functional twice. Monotonicity and linearity
in the argument transport each one-sided bound through
both applications, doubling the exponent. A set digit
adds a one-step shift. With S the resulting upper row
sum, choose

    t = max(0, floor(log₂ S)+1−p).

Divide every coefficient by 2^t, rounding down in
the lower row and up in the upper row. Add t to the
doubled exponent. The new upper row sum is below
2^p+4 by the four rounding errors. The lower sum is
no larger, by evaluating at the all-ones initial
window. `digit_limit` bounds the intermediate digit
row sum by 81 times the square of the old sum. A port
must widen before products and ceiling additions.
The exponent needs separate storage. The model
uses natural arithmetic.

## Where the bound stops helping

[TRoundStudy](../TRoundStudy.lean) compares 13 precisions against exact powers
on 265 extents and probes all 67 powers of two through
2^66 without expanding their counts. At p = 8 the
lower bound already vanishes at 2^11 in the second
sweep. At p = 48 the first such case is 2^57. Even
with p = 64 and a positive lower bound throughout
that sweep, equality of rounded counts is uncommon.
The proof guarantees containment for every precision,
with no universal positive relative accuracy claim.

Store scaled endpoints. Never materialize a huge
power of two simply to compare their leading bits.
A zero lower bound can trigger a precision increase
or return an inconclusive answer.

Replay [TRound](Data/TRound.csv) with `lake exe TRoundStudy | cmp - Research/Data/TRound.csv`.
