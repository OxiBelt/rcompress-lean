# Optimal run spelling for Brotli prefix descriptions

This study concerns [RFC 7932 §3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.5).
An input to this encoder is a sequence of code **widths**. Its commands
are consumed while constructing a decoder. An error in spelling can
alter all subsequent data bits. The word "literal" below means an
explicit width in 0 through 15.

## What a repeat covers

Keep the last positive width (initially eight), the previous repeat
tag and the cumulative count for that tag. A literal resets the chain.
Tag 17 produces zero with radix 8. Tag 16 produces the remembered
width with radix 4. A digit x in [0,r) sets the new count to

```text
r * max(0, old - 2) + 3 + x
```

where old is zero on a tag change. Emit the increase in count.
Charging every cumulative count separately would expand the wrong
sequence. The forward grammar lives in
[Prefix](../RCompress/Formats/Brotli/Prefix.lean).
[WidthProgram](../RCompress/Spec/WidthProgram.lean) defines script
semantics with state transitions and explicit byte-independent bits.
[ProgramInverse](../RCompress/Spec/ProgramInverse.lean) recovers a
supported script and exact consumed bits from **any** successful
width parse. Conversely, a fitting script ending at a nonzero width
round-trips at its Kraft mass with arbitrary remaining bits.

Consider a maximal positive-length run of n equal widths w. Reserve
m = 1 literal if w is positive and the anchor differs, m = 0 otherwise.
The start must be fresh for the relevant repeat, or a mandatory
literal must reset it. Splitting a live chain in the middle requires
different state. After a nonzero run the anchor is w. A zero run
leaves it unchanged.

## Pooling lemma and exact search

[RunCapacity](../RCompress/Cost/RunCapacity.lean) gives the maximum
size C(i) of a single chain with i digits. C(0) = 0, C(1) = r+2 and
C(i+1) = r(C(i)−2)+r+2 for positive i. The inverse numeral routine
fits any size at least three in at most i digits exactly when it is
at most C(i). Also C(i)+C(j) ≤ C(i+j). Consequently many independent
chains, even with an artificial reset between adjacent ones, can
cover no more than one chain with their total digit budget.
[RunClassify](../RCompress/Spec/RunClassify.lean) checks the reduction
from real command histories to this relaxation.

Let x = n−m, and let T be the least digit count covering x, or zero
if x < 3. For each i from 0 through T use

```text
l(i) = n − min(x, C(i))    if x ≥ 3
l(i) = n                   otherwise
```

literals followed by one chain for the rest. Every such pair is
attained, and every rival is weakly dominated in both counts.
The staircase strictly decreases in literals as i increases.
These statements concern the two counts, with the price and
availability constraints applied afterwards. See
[RunEnvelope](../RCompress/Spec/RunEnvelope.lean) and the
[constructive emitter](../RCompress/Formats/Brotli/RunProgram.lean).

For literal price d and digit price q (including the two or three
extra bits), C is discretely convex. The unsaturated cost
d l(i) + q i is discretely concave. The minimum therefore occurs
at 0, T−1 or T, using saturating subtraction. Discard candidates
using unavailable symbols. A singleton costing zero is available.
The absence cases are proved separately in
[RunPricing](../RCompress/Algorithms/RunPricing.lean). The proof of
[wire optimality](../RCompress/Cost/RunOptimal.lean) uses the actual
codewords. It allows any valid supported rival spelling of the same
run under the same auxiliary book.

Three real auxiliary alphabets in
[RunWinners](../RCompress/Experiments/RunWinners.lean) establish the
need for all three indices in a price-independent menu. For eight
copies of width three and the default initial anchor, the costs in
bits are as follows.

| d | q | all direct | six repeats | seven repeats |
|---:|---:|---:|---:|---:|
| 1 | 7 | **8** | 9 | 15 |
| 1 | 4 | 8 | **6** | 9 |
| 4 | 3 | 32 | 11 | **10** |

## One comparison and the price of greed

For positive literal prices and q ≤ 7 (radix 4) or q ≤ 8
(radix 8), T−1 already beats or ties all direct whenever
q(T−1) ≤ d C(T−1). Only r = 4, T = 2, d = 1, q = 7 can violate it.
The [threshold theorem](../RCompress/Cost/RunRegret.lean) proves
the following rule for all run lengths.

1. If T = 0 use literals.
2. In the exceptional case use literals through x = 14, otherwise two digits.
3. In every other case use T−1 digits if d(x−C(T−1)) < q, else T.

Always using T loses at most seven bits per run under these prices.
Both radices attain the bound. At the first row of the table, using
two digits spends 15 bits against eight direct. For x = 11 zeros,
d = 1 and q = 8, the last choice costs 16 against nine with one
digit. Do not apply this rule to missing symbols or a zero-bit
literal. Equal-price optima can have different histograms and
affect subsequent retraining.

## A global minimum for the flat byte book

The specification requires all 256 symbols to be active with
eight-bit words. [FlatGrammar](../RCompress/Spec/FlatGrammar.lean)
rules out simple descriptions and recovers the precise fields
and 256 width-eight expansions. [FlatBound](../RCompress/Cost/FlatBound.lean)
proves a lower bound on the entire accepted description, including
HSKIP and the auxiliary fields.

* A singleton needs all remaining fields, at least 2 + 15×2 bits.
* With regular auxiliary codes, at most three repeat digits cover
  at most 86 widths. At least 170 literal bits are then necessary.
* With four or more digits the repeat code must be present. It is
  ninth in transmission order and at most three fields can be
  skipped. Six fields cost at least twelve bits. A one-bit repeat
  adds a two-bit field penalty, giving 2 + 14 + 4×3 = 28. Wider
  repeats require at least 2 + 12 + 4×4 = 30.

[FlatWitness](../RCompress/Experiments/FlatWitness.lean) attains 28.
Skip three entries and transmit lengths **3, 3, 3, 3, 0, 1**.
The four unused width-three entries complete the Kraft sum with
a width-one tag 16. Each filler costs the same as a zero field.
Emit four radix-four digits for 256, taking the initial anchor
of eight. This beats both the 32-bit singleton-eight description
(zero payload bits) and the earlier 42-bit singleton-repeat writer.
Removing all unused symbols would discard the optimum. The bound
covers one particular literal alphabet, without claiming an optimum
for a complete meta-block or the choice of the data alphabet itself.

## Reproduction and handoff

```sh
lake build RunStudy Vectors
lake exe RunStudy --oracle
lake exe RunStudy --grid | cmp - Research/Data/RunGrid.csv
exe=.lake/build/bin/RunStudy
$exe --vector source > .lake/source.bin
for mode in old direct best
do
  $exe --vector "$mode" > .lake/sample.br
  wc -c .lake/sample.br
  brotli -dc .lake/sample.br | cmp - .lake/source.bin
  .lake/build/bin/Vectors unbr 256 < .lake/sample.br | cmp - .lake/source.bin
done
```

[RunStudy](../RunStudy.lean) traverses every complete raw command
script for lengths 1 through 13 with initial anchor eight and targets
0, 8 and 3, then tries all 49 combinations of two symbols each
absent or priced at depth 0 through 5. A second oracle generates
chains forward with the parser transition and solves unbounded
knapsack for every length through 1,128, reserving the mandatory
literal. It explicitly allows adjacent independent chains. The
chosen programs also replay against the transition semantics.
The counts were 2,087 scripts, 1,911 short problems and 165,816
full-range problems. The price grid includes synthetic combinations
that need not coexist in a legal book. Brotli CLI 1.2.0 and the Lean
decoder recovered all 256 source bytes from 270, 269 and 268 bytes
respectively.

[The positive price sweep](Data/RunGrid.csv) has 84,600 problems
and records distinct candidate counts. All staircase points require
439,575 evaluations in this model. Distinct corners require 253,050.
Always filling the suffix misses 503 times and loses 1,311 bits in
aggregate. This artificial grid assigns no workload probabilities.
The list baseline can evaluate duplicate indices for small T.
No CPU speedup follows from the count.

For an independent implementation, tabulate T and C(T−1) by radix
and free length, or scan the five radix-four and four radix-eight
positive capacities sufficient through 1,128. Store counts and
postpone command materialization until the book has been selected.
Compute the inverse numeral only for the winner, at most five
digits. Writing costs l+k commands, including zero-bit literals
unless specialized away. The reference list builder appends to
the end during numeral recursion, so it can copy quadratically
many digit cells in T. A fixed-size reverse buffer avoids this.
Reproduce the three sharp rows, all availability cases and the
three full vectors before comparing implementation costs. Track
bit savings, scratch space and decoder work separately.
