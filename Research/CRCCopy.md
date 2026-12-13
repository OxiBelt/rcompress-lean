# A CRC-32 update for a whole backward reference

The previous [checksum study](Checksums.md) establishes table lookup,
slicing by four, linearity, and a concatenation formula. Its direct
shift runs eight reflected ticks per byte of displacement. This work
builds fast displacement operators, then collapses a complete copy
or an interior cut of it to three prefix states and one product
with a data-independent coefficient. The final checksum follows
[RFC 1952](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1)
with the reflected CRC-32 polynomial.

## Semantics of prefix queries

Positions count **bytes already seen**. Prefix state C(i) is the
internal CRC of the first i bytes. Keep the initial all-ones value
and postpone the final complement. Suppose the source ends at
position B, with distance d > 0. To find the CRC after n more
bytes of the copy, set q = floor(n/d), r = n mod d, and read

* p = C(B − d)
* s = C(B)
* y = C(B − d + r)

Use XOR for addition in the following CRC formulas. Let T be the
linear map induced by one byte of zero-bit displacement, eight
applications of `CRC.tick`. The new state is

    y + T^r (I + T^d + … + T^(qd)) (s + p).

To see why, write P for the d bytes preceding B. A traversal of
P sends p to s. Two starting states differing by x finish that
same traversal with difference T^d x. The first increment is
s + p. Each further increment is the preceding increment
translated through the same P. The q extra full copies thus
bring the cumulative difference from p to the sum in
parentheses applied to s + p. The r residual bytes take p to y,
so translate that entire difference by T^r before adding it.
The initial traversal **already in the history** accounts for
the identity term. Dropping it fails even at n < d.

`LZ.spell` splits periodic output into whole periods and a
residual prefix. `CRC.span` proves the cumulative difference by
induction. `copy_eq` establishes the formula, including d = 1
and r = 0, without a non-overlap restriction.
`LZ.Copy.first` and `Preserves.interval` lift it from that
construction to any copy satisfying the independent indexed
relation. `CRC.atCut` proves the final digest, including an
interior cut. `LZ.Updates`, `Preserves.query` and `Step.source`
give a reusable interface for token processing. A literal reads
the current prefix. A copy reads only the three positions
above, with coincidences allowed. All lie in the prior history.

## One word represents the linear operator

Represent the identity by e = 0x80000000. Its first 32 successive
bit states visit the coordinate vectors. To evaluate the action
of a coefficient c on x, initialize to zero and, for i = 0…31,
tick the accumulator and XOR in c if bit i of x is set. This
ordering is essential in reflected coordinates.

In `CRCProduct`, `buildTop` proves that after m steps with e,
the result is x shifted left by 32 − m, modulo 2^32.
`identity`, `action` and `xorProduct` prove that this 32-step
product commutes with displacement of its coefficient and
distributes over its XOR. Thus the image of e suffices for every
linear combination of displacements used here. We never need a
general 32-by-32 matrix. This is a restriction to polynomials in
one linear operator.

`multiplier n` computes M(n) = T^n e by halving n, squaring
the half-distance coefficient and optionally ticking eight
times. `levels_iff` proves that at most b products suffice for
this routine exactly when n < 2^b. `jump_eq` and `reduce`
recover the prior concatenation specification for arbitrary
finite lengths. During copy evaluation the required coefficient
is

    F(d,n) = M(r) + M(r+d) + … + M(r+qd).

With F available, one product and two word XORs suffice for the
new state. The 32-step cost is independent of distance and
length. Prefix acquisition, coefficient generation and output
delivery are separate costs.

## Two coefficient builders

`state d m` contains the displacement M(dm) and the sum of the
first m powers beginning at the identity. `link_eq` proves a
two-product concatenation rule, and `sumPower_eq` proves
binary powering. The baseline `factor` builds the pair at q+1
then advances the sum by r. For n < d it needs just M(n).

The second builder `shortFactor` starts at one period, uses
two products per doubling and one per odd extension (`more_eq`),
then stops at q. It adds the last vector by XOR, without
building the q+1 displacement. It skips translation when r = 0.
`short_eq` proves the same coefficient for every positive d.
The implicit ladder precondition is q ≥ 1. Only the n ≥ d branch
calls it.

Let L be binary length with L(0) = 0. The baseline pair cost
is A(0) = 0, A(j) = A(⌊j/2⌋) + 2 + 2(j mod 2) for positive j.
The short cost B(1) = 0 uses the recurrence
B(j) = B(⌊j/2⌋) + 2 + (j mod 2) for j > 1.
For n ≥ d the two setup counts are

| Builder | Number of 32-step products |
|---|---|
| Baseline | L(d) + A(q+1) + L(r) + 1 |
| Short | L(d) + B(q) + (0 if r = 0, otherwise L(r) + 1) |

Both use L(n) when n < d. These are abstract setup counts for
the specified schedules. They omit the one final application,
the XORs outside products, the integer operations, and at most
eight additional ticks per multiplier level. Both use
O(log(n+1)) work and stack for n > 0 at fixed word size.
The d-dependent branch requires d ≤ n.

### A carry can reverse the comparison

`carryCost` proves B(q) + 7 ≤ A(q+1) + L(q) for positive q.
Adding one to q may remove many set bits. For n ≤ 258 the
combination of the quotient bound and the r = 0 case proves
`prefers`, a weak improvement in product count for all d > 0.
`CRCEnvelope` proves a sharp maximum of **22** products for the
short construction by checking 258 possible positive quotients
against an upper envelope. For a fixed quotient, d ≤ ⌊258/q⌋
and r ≤ d−1, so monotonicity bounds both multiplier counts.
The envelope proof is by kernel reduction. At length 255 and
distances 1 and 2, the bound is attained and both schedules tie.

Do not extrapolate this comparison to larger ranges.
`reversal` proves that d = 2, n = 511 costs 25 products for the
short schedule and 24 for the baseline. For a one-off query the
per-byte table update can also be cheaper, especially for a
short match. No native throughput follows from this model.

## Gzip construction

`Gzip.Symbolic.encode` emits a stored nonfinal block of at most
65535 prefix bytes and a fixed-code final block containing one
copy. Distance is positive and bounded by both the prefix
and 32768. Length is 3 through 258. `predict` computes p, y and s
in that order by three consecutive slices. The checksum fold
visits each prefix byte once. Its list slicing and length
queries add traversals. The member never constructs the copied
output. The size trailer uses (B + n) mod 2^32.
`member` accepts any valid header. `roundtrip` covers the
default header and exact decoding quota. This deliberately
uses a plain prefix to isolate checksum synthesis. Compression
of that prefix is an independent choice.

## Evidence and replay

The [histogram](Data/CRCCost.csv) covers all 33408 pairs
3 ≤ n ≤ 258, 1 ≤ d ≤ n, including the exact boundary.
All 33408 generated coefficient words were distinct. Only
(1,255) and (2,255) tied in the setup comparison.
The wider loop checks 66564 cuts (d,n independently 1…258)
against bytewise copying into a growing array and CRC table
updates, and compares both coefficient algorithms. The basis
runner checks all 32 coordinates at each byte length 0…258
against repeated bit steps, then checks five compositions
including a displacement greater than 2^95 bytes.

All [ten members](Data/CRCCopies.csv) decoded with the Lean
member reader, its streaming counterpart, and GNU gzip 1.14.
The independently compressed plain bytes yielded matching CRC
fields. The runner also checks exact-budget rejection, changed
CRC fields and six rejected parameter sets.

```bash
set -euo pipefail
lake build CRCStudy Pipe
lake exe CRCStudy --basis | grep '8288 basis translations, 5 composed jumps'
lake exe CRCStudy --cases | cmp - Research/Data/CRCCost.csv
lake exe CRCStudy --vectors .lake/crc-cuts | cmp - Research/Data/CRCCopies.csv
for f in .lake/crc-cuts/*.gz
do
  .lake/build/bin/Pipe gzip 257 66000 < "$f" | cmp - "${f%.gz}.bin"
done
set -euo pipefail
for f in .lake/crc-cuts/*.gz
do
  key=${f%.gz}
  gzip -dc "$f" | cmp - "$key.bin"
  gzip -nc "$key.bin" | tail -c 8 | head -c 4 | cmp - "$key.crc"
done
echo "10 gzip comparisons"
```

## Handoff

Keep positions in member coordinates. Reset prefix states and
byte count between members. Pass the internal state through the
copy operation and complement only once at the end. Validate
source range and the requested cut before using prefix indices.
Check the final output bound separately. A checksum cannot stand
in for the semantic match proof.

A dense prefix state for each byte can dominate the budget.
When a parser already gives the tokens, plan the cuts needed by
later queries and keep only live states. Repeated (d,n) pairs
can share coefficients across messages, since the coefficients
are independent of bytes and initial state. For all legal
lengths n < d, one shared M(n) per length suffices. Investigate
selective storage and reversible reconstruction of F to avoid a
dense triangular table for the remaining cases.
