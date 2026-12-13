# Six FSE tables bound a Zstandard Huffman tree description

## What was optimized

A Zstandard literal tree has up to 256 leaves. Serialize all weights up
to the final present byte, excluding that byte's inferred weight. A
nibble spelling can represent 1 through 128 explicit weights. The other
spelling must fit a normalized-count description and two interleaved
FSE states into at most 127 bytes. Both spellings have a separate
one-byte tag. See [RFC 8878 §4.2.1](https://www.rfc-editor.org/rfc/rfc8878#section-4.2.1)
and [the normalized-count grammar](https://www.rfc-editor.org/rfc/rfc8878#section-4.1.1).

The comparison class here uses accuracy five and **positive powers of
two on all twelve weight values**, summing to 32. This reserves space
even for unseen values. The class is easy to compile and analyze. The
bounds below permit arbitrary choices within the class for each input.

| Weight domain | Worst optimal transition bits | Worst optimal payload bytes | Including tag |
| --- | ---: | ---: | ---: |
| Arbitrary length 2–255, values 0–11 | 927 | 124 | 125 |
| Valid complete literal tree | 791 | 107 | 108 |

These are minimax results. There are upper bounds for every input and
specific inputs forcing the bounds even after inspecting the input.
The transition and payload optimizers may differ. In the second row,
the witness forces both bounds and is too long for a direct spelling.
The results do not cover accuracy six, zero counts, minus-one counts
or arbitrary normalized distributions. No native speed claim follows.

## Exact price

Use a complete five-bit length-limited prefix tree on the twelve
indices. For price `k` allocate `2^(5-k)` states. The spread changes
where those states occur. It cannot change the width of a transition
for the symbol. The normalized split has every interval at width
`k`. [Dyadic.edge](../RCompress/Formats/Zstd/Huffman/Dyadic.lean)
connects this arithmetic to actual FSE decoder cells.

Write `w` for the explicit list and `u` for its first `max(0, |w|-2)`
elements. With at least two symbols, starting the two backward
encoders on the final pair spends no transition bits on those two
symbols. With positive widths a terminal update at zero bits always
stops. Count the two five-bit states and the reverse end marker.

```text
B(k) = sum over i in u of k[i]
D(k) = ceil((4 + normalized count bits) / 8)
S(k) = D(k) + floor((10 + B(k)) / 8) + 1
```

[DyadicCosts](../RCompress/Formats/Zstd/Huffman/DyadicCosts.lean)
proves existence, exact length, and correctness against `WeightSpec`.
[BankWire](../RCompress/Formats/Zstd/Huffman/BankWire.lean) proves
that any description of the same positive distribution has the same
length, and that any legal choice of the two initial states and unused
terminal bits takes at least this many bytes. In particular, rounding
the sum of both bit counts just once is unsound.

The count description always takes 6–8 bytes. Each of the twelve
positive counts costs at most five bits. For the lower bound,
with remaining mass `r` the coded positive value is at least two,
so the truncated field costs at least `floor(log2(r+4))` bits.
The first three remaining masses are at least 32, 16 and 12.
Two removals cannot leave 10 or 11 since the two removed powers of two
would have to sum to 22 or 21. Each subsequent remaining symbol needs
one state. This gives at least 37 field bits plus four log bits.
See [the upper](../RCompress/Cost/DyadicHeader.lean) and
[lower](../RCompress/Cost/FullFloor.lean) proofs.

## Unrestricted stress case

Train a dense package-merge tree on the charged histogram. Its
transition price is optimal, even with zero observations. Alternatively
give the first, middle, or last four values price three and the other
eight price four. Three prices sum to eleven at every index. Hence the
smallest transition bill is at most `floor(253*11/3) = 927`.
These three descriptions cost 6, 7 and 7 bytes respectively. Using
their individual roundings, at least one payload costs at most 124
bytes. The generic training bound alone only gives 126 bytes.

For a lower witness repeat the twelve values in order 21 times, then
append three zeros. For any full vector, `sum k >= 44` and
`sum k + k[0] >= 47`. Sum the pointwise supporting lines
`10 <= 2^(5-k) + 2k` and, for the second inequality at index zero,
`16 <= 2^(5-k) + 4k`. Hence `21 sum k + k[0] >= 927`.
The trained payload costs 125 bytes. The first fixed table costs
124 with the same transition bill. This is a counterexample to
optimizing the body alone. The weights themselves fail the outer
Kraft sum. See [WeightBank](../RCompress/Algorithms/WeightBank.lean)
and [BankLimit](../RCompress/Cost/BankLimit.lean).

## Using the outer Kraft constraint

The mass of weight zero is zero and the mass of a positive weight
`i` is `2^(i-1)`. The explicit list has mass at most 2047 because
the depth is at most eleven and the final leaf has positive mass.
A charged prefix also has mass at most 2047.

The discovery program maximizes a common transition lower bound on
nonnegative rational histograms with the length and mass ceilings.
It starts with three constraints from the fixed tables. After each
rational simplex solve, clear denominators and train a package-merge
tree to separate the current histogram. Insert a violated inequality
and solve again. The run ended with 29 table constraints and objective
`49864/63`. The dual multipliers on length and mass were 3 and 1/63.
This search has finite fuel and supplies hypotheses. Its correctness
is unnecessary for the theorem.

Six active rows suggested the following regularized construction.
Start from the common price vector

```text
index   0 1 2 3 4 5 6 7 8 9 10 11
price   3 3 3 3 3 3 3 4 5 5  5  5
```

For table `j` in 1 through 6 change just price `j` to 4. This
frees the two excess states. One search row had a different placement
of a price four among the high weights, which the independent
certificate allows us to simplify. Each complete row has a six-byte
description. Select a least frequent charged value in 1 through 6,
breaking ties by the smallest index. It minimizes costs within these
rows. For each index `i` the weighted sum of the six prices satisfies

```text
sum over j=1..6 of 2^(j-1) * price_j[i] <= 189 + mass(i)
```

So the minimum transition cost is at most
`floor((189*253 + 2047)/63) = 791`, giving 107 payload bytes.
[CapacityBank](../RCompress/Algorithms/CapacityBank.lean) proves
the selection rule, the certificate and its application.

Repeat `[0,1,2,3,4,5,6]` 32 times, then append 29 zeros and
`[0,5]`. The total mass is 2032. The implicit final five closes
the tree at depth eleven. The final five **table indices** 7–11
need at least five states, so the first seven can occupy at most
27. Apply the two supporting lines to those seven prices. Their
sum `K` is at least 22 and `K + k[0]` is at least 25. Therefore
`32 K + 29 k[0] >= 3*22 + 29*25 = 791`.
[CapacityLimit](../RCompress/Cost/CapacityLimit.lean) checks the
complete witness and arithmetic. The arbitrary-stream lower bound is
`RCompress.Zstd.Huffman.Dyadic.difficult` in `BankWire.lean`.

## Handoff and evidence

* For a fixed-table path keep six counters and skip the last two
  explicit weights. Seven indexed counters including zero suffice
  in the Lean version. Each fits eight bits. Select with five
  comparisons, then use the corresponding precomputed distribution
  and its inverse. A six-row decoder bank would contain 192 states.
  A generic decoder can still build one table from the wire.
* For a size-oriented path compare exact bytes for the six-row winner,
  package-merge and direct nibbles where legal. `send` prefers direct
  ties, then the six-row choice. It handles a singleton via nibbles.
  `send_spec` ensures that the empty fallback on the internal option
  is unreachable for complete trees. Dense training handles twelve
  symbols at depth five. Its cost is constant in the list length after
  the histogram pass. Both alternatives take linear work in the
  number of weights in the fixed-state model. The current Lean encoder
  still searches up to 32 cells per transition and materializes bits.
  The counter storage bound excludes the input, output and proof
  prototype's lists.
* The unrestricted three-row choice is useful as a bound and a
  diagnostic. Apply the six-row bound only after establishing outer
  completeness. For small blocks compare the entire literal section
  against raw and RLE, including stream lengths and header fields.
* `lake exe BankStudy` reproduces the rational search, two complete
  frames and 2,550 shifts of the hard tree with different zero
  placements. The six rows tied training in bytes on every shift.
  `lake test` checks all 255 explicit lengths with balanced trees,
  suffix preservation, both witnesses and the frame readbacks.
  These are diagnostic families, without a corpus ranking.
* The external Zstandard CLI 1.5.7 decoded the single- and four-stream
  frames to the exact 974-byte input. They use the same 108-byte tree
  description. They measure 912 and 921 bytes, respectively. Four
  streams increase this size. Any parallel decode advantage is a
  hardware hypothesis.

```sh
lake build BankStudy
tool=.lake/build/bin/BankStudy
"$tool" source > /tmp/bank-source
for mode in one four
do
  "$tool" "$mode" | zstd -qdc | cmp - /tmp/bank-source
done
```
