# An exact rank width in one integer quotient

For the [mixed tile family](ContainerTileFamily.md)
let n be the variable byte extent, with 0 ≤ n < 2^63.
The exact least bit width of a rank at known n is

    0                                           if n < 4
    floor((6557026941221840936 n − 421483121694705298)
          / 10468093703335306837)                otherwise.

[TileExact](../RCompress/Formats/Container/TileExact.lean) proves this equality for the entire range.
Under the [serialization hypotheses](ContainerTileMinimum.md)
it is also the minimum number of bits in an exact
checkpoint for all later acceptance decisions on
this family. At other extents only the combinatorial
statement is asserted.

## Finding small constants

Write the [two affine tests](ContainerTilePlane.md)
as bounds on q w. Compute convergents a/b of L/q
and put c = floor(b K/q). A useful candidate must
satisfy both

    b H n + 2 b + c q ≤ a q n + b J
    a q n + b K < b L n + (c+1) q.

These inequalities are affine in n. The executable
search checks the two endpoints of the entire range.
The successful triple is

    a =  6557026941221840936
    b = 10468093703335306837
    c = 10889576825030012134.

It follows that a n − c ≤ b w < a n − c + b.
As w is an integer, this forces the ceiling of
(a n − c)/b. Folding the ceiling into a floor gives
the subtraction c+1−b in the formula. The Lean proof
`rounded` verifies the final arithmetic implication
directly, independently of how the triple was found.
The kernel checks every extent below 463 against the
original recurrence. Without the first branch the
natural quotient would overestimate at two and three.

## Porting contract

Use unsigned arithmetic. Validate the upper extent
before computation and return zero before subtracting
on the short path. The product is below 2^126, the
subtraction cannot borrow and the result is below
2^63. The divisor exceeds the signed 64-bit maximum.
`word_eq` proves refinement for the executable
64-bit interface and its 128-bit arithmetic, including
rejection. Query work uses no count table or data
dependent loop. This establishes a cost in arithmetic
operations. The relative cost of division needs
separate evaluation.

[TExactStudy](../TExactStudy.lean) repeats the convergent search, checks exact
counts at small sizes and independent interval
enclosures on larger probes. Five of the 4,859 cases
are outside the domain. The highest modeled room
extent, 2,635,249,153,387,078,799, requires exactly
1,650,673,005,543,083,958 index bits. This is a
mathematical capacity result. It does not require
allocating that many bits.

Replay [TExact](Data/TExact.csv) with `lake exe TExactStudy | cmp - Research/Data/TExact.csv`.
