# Exact field alphabets for Zstandard literal encoding

A [longer-first canonical word](https://www.rfc-editor.org/rfc/rfc8878#section-4.2.1.3)
is a pair of a numerical value and a bit length. A missing word is
`(0,0)`. Which pairs can ever appear in a transmitted book, and how
many bits must a table lookup disclose?

## Exact answer

| Width | Possible values | Count |
| --- | --- | ---: |
| 0 | 0 | 1 |
| 1 through 8 | 0 through `2^width-1` at each width | 510 total |
| 9 | 0 through 253 | 254 |
| 10 | 0 through 251 | 252 |
| 11 | 0 through 251 | 252 |

There are **1,269** reachable pairs. The proof of reachability
requires a book with an actual serialized description, plus an
in-range table index. It includes every absent entry and ignores
out-of-range padding.

[HighRanks](../RCompress/Prefix/HighRanks.lean) starts from the
[eight-bit bound](ForwardLiterals.md). For width `k+1`, the number
of slots available at that width or below in the tree is

```text
t = base(k+1) + count(k+1) = 2 * (2^k - used(k)).
```

It is even and at most the number of leaves at least that deep.
With a total list length of at most 256, taking all 256 slots
leaves no shorter leaves. For width nine or more this contradicts
the equation. With 254 slots, at most two shorter leaves are
available. Such leaves can fill the entire shallower level, or at
most three quarters of it. For width ten or more either case rules
out 254. [FieldRange](../RCompress/Formats/Zstd/Huffman/FieldRange.lean)
turns these inequalities into bounds on compiled entries.

[FieldWitness](../RCompress/Formats/Zstd/Huffman/FieldWitness.lean)
constructs books attaining every value. At widths one through eight
use a flat tree. The other width vectors start with the maximum
number of entries of that width and end with the following shorter
widths.

| Leading entries | Tail |
| --- | --- |
| 254 nines | 1, 8 |
| 252 tens | 1, 2, 8 |
| 252 elevens | 1, 2, 3, 9 |

The tree `[0,1,1]` witnesses an absent entry. Each construction
passes the omitted-final-leaf proof and the
[weight serializer](WeightBank.md). The theorem `Fields.exact`
gives both directions.

## Layouts and lower bounds

All sizes here are logical **payload bytes**. They exclude allocation,
alignment, container lengths, a common layout discriminator, temporary
construction data and the output stream. Table size is not compressed
file size.

* **Independent ordinal.** Rank a field by its value plus the start
  of its width class. Widths 0–8 start at `2^k-1`. The final three
  offsets are 511, 765 and 1,017. Invert the lower range by the integer
  logarithm of one plus the rank. [FieldOrdinal](../RCompress/Formats/Zstd/Huffman/FieldOrdinal.lean)
  proves that eleven bits suffice and are necessary for a fixed-width
  entry decoded without book metadata or a symbol index. The lower
  bound injects all 1,269 pairs into any proposed alphabet.
  [FieldWindow](../RCompress/Algorithms/FieldWindow.lean) reads two
  bytes, or three at bit offsets six and seven. Positions outside
  the array contribute zero. The packed length is `ceil(11n/8)`;
  fewer than eight trailing bits cannot create an extra entry.
* **Shared byte identifiers.** Order leaves by longest width first
  and by symbol within each width. Let `deep(k)` count widths at
  least `k`. For a positive width `k` the identifier is
  `deep(k+1) + earlier(k)`. All absent entries share the active
  count. Each level stores two bytes. The inclusive maximum
  `deep(k)-1` fits because the maximum depth is attained.
  Subtract `deep(k+1)-base(k)` from a live identifier to recover
  its numeral. An empty level is never selected. Binary search takes
  at most four threshold tests. See [RankFields](../RCompress/Formats/Zstd/Huffman/RankFields.lean),
  [RankLookup](../RCompress/Algorithms/RankLookup.lean) and
  [RankTable](../RCompress/Algorithms/RankTable.lean).
  Size is `n+2d` at depth `d`. This is strictly smaller than
  independent ordinals exactly when `16d < 3n`. A full 256-way
  book forces eight bits per identifier even with unlimited shared
  metadata if the decoder sees only the book and the identifier.
  [BookLayouts](../RCompress/Cost/BookLayouts.lean) proves these
  claims.
* **Per-book packed identifiers.** Let `a` be the number of active
  symbols plus one if any in-range position is absent. Choose
  `w = ceil(log2 a)`. [SparseIDs](../RCompress/Cost/SparseIDs.lean)
  proves this is minimal for the given book. Active symbols must be
  distinguishable by uniqueness of the canonical rank. Any absent
  position contributes one more necessary identifier. The shared
  assignment attains the bound. The
  [packed implementation](../RCompress/Algorithms/PackedIDs.lean)
  spends `2+ceil(wn/8)+2d` bytes, including one stride and one
  last-index byte. Identifier extraction takes at most two adjacent
  bytes.
* **Smallest.** Price all three before constructing one. Prefer the
  independent form on ties, then the byte identifiers. The
  [plan](../RCompress/Algorithms/FieldPlan.lean) proves this minimum,
  exact output through the forward stream sink and a tight 278-byte
  worst case among these choices. A depth-eleven witness attains
  278. A depth-one tree at positions 0 and 255 needs only 68 bytes
  with the sparse form, compared with 258 shared or 352 independent.

This selection optimizes payload storage alone. For an implementation
with a latency budget, keep the plain two-byte pair available. The
ordinal inverse needs scalar arithmetic. The shared formats add
dependent directory reads. Consider a vector comparison of all
thresholds in a future implementation. The verified version uses
binary search. All shifts, index calculations and payload bounds
should follow the field-window proof.

## Evidence

[FieldStudy](../FieldStudy.lean) compares every lookup through index
257 against the canonical table for each selected book. The
[structured cases](Data/FieldWork.csv) and [Canterbury results](Data/FieldLayout.csv)
track tables per emitted section, cumulative and peak table bytes,
byte load slots and threshold checks. A load slot counts a requested
byte even when a boundary default supplies it. The model charges two
for a plain pair, two or three for an ordinal, and one or two for
identifiers plus the comparisons and one bias. It omits differences
in decoding arithmetic, caches and object overhead. Each file and
parser has a separate frontier over both byte columns, load slots
and threshold checks. The size-only selector need not dominate.

For identity parsing of `alice29.txt`, peak plain payload was 246
bytes. The sparse table reduced it to 132, while load slots rose
from 304,178 to 1,034,456. For greedy `ptt5` the separate sparse
form peaks at 280 bytes. The minimum selector keeps the peak at
278 while cutting cumulative table payload from 2,048 to 1,022
bytes. Neither observation is a throughput measurement.

The tests exercise the 1,269 entries, all terminal widths, missing
words and lengths on either side of each identifier-width change.
For every depth, construct one- and four-stream frames under all four
layouts. All 88 outputs decoded in Lean and Zstandard CLI 1.5.7.
Every layout matched the independent ordinal bytes exactly.

```sh
lake build FieldStudy
tool=.lake/build/bin/FieldStudy
"$tool" | cmp - Research/Data/FieldWork.csv
"$tool" .research-cache/corpus/*.bin | cmp - Research/Data/FieldLayout.csv
for k in $(seq 1 11)
do
  "$tool" --witness "$k" source one > .research-cache/fields.input
  for streams in one four
  do
    for mode in ordinal shared sparse smallest
    do
      "$tool" --witness "$k" "$mode" "$streams" > ".research-cache/fields.$mode"
      cmp ".research-cache/fields.$mode" .research-cache/fields.ordinal
      zstd -qdc ".research-cache/fields.$mode" | cmp - .research-cache/fields.input
    done
  done
done
```
