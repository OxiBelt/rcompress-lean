# Jumping to an arbitrary count with four coefficients

The [density certificate](ContainerTileDensity.md)
can use widely spaced count values. Iterating through
every intervening byte is unnecessary. [TileDoubling](../RCompress/Formats/Container/TileDoubling.lean) expresses
a shift by n as four coefficients x such that

    A(n+k) = a A(k) + b A(k+1) + c A(k+2) + d A(k+3)

for every k. The identity is (1,0,0,0). A one-step
shift maps this vector to (2d,a,b,c+d), by the
recurrence. Equivalently reduce powers of X by
X⁴ = X³ + 2.

## Binary evaluation

To compose two rows take the linear combination of
the second row and its first three shifts using the
first row as weights. `Row.composition` proves action
on the entire sequence. `Row.sum` proves that the
represented offsets add. Reading a binary digit now
requires squaring the current shift and optionally
applying one extra step. Summing the coefficients
evaluates at the all-ones initial window.

The generic `ladder` pairs each state with a work
counter. Its exact theorem gives zero digit operations
at zero and floor(log₂ n)+1 otherwise. Each row square
forms four scalar multiples of four coefficients
and three vector additions, plus the short shifts.
The recursive implementation uses a binary-length
control stack. An iterative port can visit set and
unset bits from the most significant end.

## Crossover caveat

[TDoubleStudy](../TDoubleStudy.lean) checks the translated result at offsets zero
through three against the linear recurrence. It covers
all sizes through 4,095 and four adjacent sizes at each
of four higher scales. At 262,144 through 262,147 the
four independent jumps use 76 digit steps against
1,048,582 single steps for independent replays. Yet
the largest coefficient already takes 164,202 bits.
A digit step incurs wide products. For adjacent queries
the linear window can also share work. No timing
comparison follows from the step counts.

Replay [TDouble](Data/TDouble.csv) with `lake exe TDoubleStudy | cmp - Research/Data/TDouble.csv`.
