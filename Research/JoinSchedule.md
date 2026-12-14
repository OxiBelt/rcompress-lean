# Exact joining schedules on eight bit phases

The [alignment reduction](Alignment.md) allows a finite
dynamic program even when the original set of admissible
silent blocks is unbounded. The objective here is the entire
set of efficient triples. Decreasing any coordinate counts
as an improvement with the other two fixed.

1. Final byte length, with rounding only at the end.
2. Sum of per-component work weights for nonzero entry phases.
3. Number of inserted empty blocks.

Inputs are independently admitted ordered sequences. The
optimizer can insert empty blocks, rewrite final flags
and adapt stored gaps. It keeps the compressed data codes,
block boundaries within each component and component
order. It does not optimize a reparse of the plaintext.

## Reduce each component to two numbers

Store B, its unpadded standalone bit length, and optionally
D, the position immediately after the three opening bits
of its first stored block. Use bit counts starting from
zero. Given entry position p the absolute end is

    p + B                                     if D is absent
    B + 8(ceil((p+D)/8) − ceil(D/8))         otherwise.

After the first alignment the remaining blocks have the
original phases. [JoinEffect](../RCompress/Algorithms/JoinEffect.lean)
proves this formula even when the stored gap was nonzero.
It avoids generating trial bit strings during pricing.

For each incoming phase i, enumerate the local actions from
the earlier reduction. Write z for the end position obtained
by applying the chosen filler, then the formula above, to
i. The next phase is z mod 8. The price increment is
floor(z/8), the component work if its **post-filler**
entry phase is nonzero, and the filler block count.
[JoinEdge](../RCompress/Algorithms/JoinEdge.lean)
proves that subtracting the incoming number of complete
bytes makes this transition independent of the absolute
offset. The terminal state costs a single byte when the
remaining phase is nonzero, otherwise zero.

## Oracle and pruning proof

[JoinPlay](../RCompress/Formats/Deflate/JoinPlay.lean)
checks action membership and reconstructs concrete pieces
from a command sequence. Its plans are exactly the
reduced plans. [JoinCatalogue](../RCompress/Oracle/JoinCatalogue.lean)
gives a complete executable oracle over the action lists
and a proof of the emitted sizes. Use this exponential
algorithm only for small inputs.

[JoinFront](../RCompress/Algorithms/JoinFront.lean)
keeps a list of incomparable schedules. A current
weakly better point prevents insertion. Otherwise remove
all points weakly worse than the incoming point and
insert it. Equal triples keep the first processed
representative, which is the rightmost one in the list
given to the right fold. Nonnegative additive prices
preserve dominance under every common preceding action.

[JoinTable](../RCompress/Algorithms/JoinTable.lean)
computes the eight suffix frontiers backwards.
For each local action and matching next phase, extend
each retained suffix and reduce the union. At every step
all returned options belong to the catalogue. For every
catalogue entry one retained entry is no worse on all
three axes. [JoinOptimal](../RCompress/Algorithms/JoinOptimal.lean)
links this fact to the original unrestricted plan relation.
The `optimal` equivalence covers the precise achievable
Pareto set, and `unique` rules out duplicate returned
prices. The `paid` theorem verifies the exact byte price
and decoded plaintext of any returned plan selected
for a nonempty independent source list.

## Size and work bounds

Let n be the number of remaining components, V the sum
of their separately packed byte lengths plus one when
the incoming phase is nonzero. Each transition can
save at most one byte from direct packing and add at
most five from alignment. Empty-block count rises by
at most three. [JoinRange](../RCompress/Cost/JoinRange.lean)
bounds all retained byte prices by V−n…V+5n and block
counts by 0…3n. For each byte and block-count pair,
only the smallest work can survive. [JoinCap](../RCompress/Cost/JoinCap.lean)
uses injective finite numbering to prove the following
per-row bound, independent of the work weights and
compressed lengths.

    W(n) = (6n+1)(3n+1).

Across all phases, the local menu sizes have sum 17
and sum of squares 39. [JoinWork](../RCompress/Cost/JoinWork.lean)
bounds the next layer by 17 W(n) candidates and
39 W(n)² modeled dominance tests. The comparison model
charges two full passes over the current frontier even
when the first one exits early. It excludes the bit
length of unbounded integers and machine allocation.
Summing gives O(n³) candidates and O(n⁵) worst-case
dominance tests over n layers in this simple implementation.
There are O(n²) live price records per layer. Allow O(n³)
retained decisions for witness paths, separately from
the payloads and output. The asymptotic deductions use
the per-layer bounds. No tight worst-case claim is made.

## Evidence

The independent small oracle enumerates no insertion,
one through three fixed blocks, an empty stored block,
a shortest complete dynamic block and stored followed
by fixed. This includes choices outside the reduced
menu. It computes costs from emitted bits at the
actual positions. On every length through three over
four fixed or mixed components and every incoming
phase, the table covered all 182120 layouts. All 2582
returned triples across 680 problems were incomparable
and had witnesses in both exhaustive enumerators.

[ChainStudy](../ChainStudy.lean) also records four
[synthetic frontiers](Data/GridTests.csv) with varied
weights and the full [corpus frontiers](Data/GridCorpus.csv).
For each file, assemble the raw streams at GNU gzip
levels 1, 6 and 9 to form a triple payload. Separately
assemble the eleven level-six operands in forward
and reverse filename order. Each order specifies a
different message, so their prices are separate.
Cost one shifted source byte per byte intersecting the
bits through the first stored opening, or the unpadded
stream if no stored block occurs. This models a
writer able to pass aligned bytes through. The general
Lean writer repacks every piece. The model is not a
measurement of its actual memory traffic.

| Order | Proposals | Peak row | Frontier | Direct bytes | Direct shifted bytes | Least bytes at zero shifts |
|---|---:|---:|---:|---:|---:|---:|
| Forward | 3269 | 66 | 45 | 733460 | 483882 | 733493 |
| Reverse | 2241 | 38 | 29 | 733460 | 731734 | 733494 |

For example, in the forward ordering the action string
`dddddssfsfd` occupies 733478 bytes, shifts 62955 modeled
source bytes and adds six blocks. The direct route adds
none. Zero shifts can be achieved with 13, 11 or 10
extra blocks at 733493, 733494 or 733496 bytes. These
trade-offs are all retained. In the action column, d is
direct, s one stored block and f a shortest fixed sequence.

GNU gzip 1.14 decoded all 94 synthetic and 115 corpus
outputs to their expected bytes after wrapping the
Lean-produced payload with the expected plaintext’s
trailer. To reproduce from the [raw corpus](Corpus.md)
use the project root and a Bash shell.

```bash
set -eo pipefail
lake build ChainStudy
lake exe ChainStudy --oracle | grep '680 frontiers, 182120 layouts, 2582 nondominated triples'
lake exe ChainStudy .lake/grid | cmp - Research/Data/GridTests.csv
for f in .lake/grid/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
done
export LC_ALL=C
.lake/build/bin/ChainStudy .research-cache/grid-fixtures | cmp - Research/Data/GridTests.csv
.lake/build/bin/ChainStudy .research-cache/grid-corpus .research-cache/corpus/*.bin | cmp - Research/Data/GridCorpus.csv
for f in .research-cache/grid-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
done
```

## Implementation notes

Call `Align.routes` once on the component list and keep
the ordering of actions and the incoming bit phase in
the result. Use `Align.send` only with the original
inputs. Do not combine two entries from different phases.
Keep sizes checked before subtracting the baseline.
A production implementation can store scores for two
neighboring layers and retain links to selected successors
for reconstruction. Weight zero, equal costs and empty
components are allowed. An empty component in a real
source still has at least one block. Query cost, delayed
commitment and peak storage can make direct or always
aligned schedules attractive. Revisit the proof if
work depends on the exact nonzero shift or on adjacent
tasks in the pipeline.
