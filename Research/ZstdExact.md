# Exact Zstandard bit pricing over the match graph

The [additive approach](ZstdPrices.md) pays no attention to the
successor FSE states. It is sharp in that class and has small but
reproducible errors. This study carries enough information to compute
the entropy cost exactly. The surprising part is the bound of three
nonempty continuations at any one boundary.

## Independent objective

Take the token expansion relation, a block-local indexed graph
and an upper limit L on the literal count before a match. Starting
from the beginning of the block, admit a path iff every token is a
legal graph edge and every sequence's leading literal count is at most
L. The final literal residue is unrestricted. Use explicit distances
and predefined tables. As elsewhere, raw and RLE blocks compete at
the end. Rewriting repeat offsets is optional **after** the parse.

The [score](../RCompress/Spec/ZstdBits.lean) of a path includes eight
bits for every literal, 17 initial state bits for a nonempty sequence
list, and all extra fields and nonfinal entropy updates. Its value
is taken from the [checked sizing transducer](ZstdQuotient.md). This
excludes variable headers, end marker and padding. It is exact for
that bit objective even when the best wire representation of the
literal pool uses RLE. `BitPath.oracle` minimizes this score by full
enumeration. `Estimate.oracle` separately minimizes the serialized
trial including framing decisions in the explicit profile.

## Solver

For position i and pending literal count p, find the nonempty
continuations from i. The earlier p bytes contribute to the next
sequence. They are already present in history. With the initial p = 0,
the following recursion accounts for all paths.

1. For a match at i, enumerate nearest-distance length records in the
   cached spans. The token prices for an explicit offset d are
   monotone in d both at the end and elsewhere. Its value affects
   the OF update and extra bits but neither length state. Thus for
   any fixed length and suffix, a nearer match dominates a farther
   match. [ZstdOffers](../RCompress/Algorithms/ZstdOffers.lean) proves
   both cases.
2. If a suffix contains another match, use its stored LL and ML classes
   to price the present sequence. Add eight times p, extras and the
   exact update widths to the stored score. Otherwise the present
   match is final. Use the zero successor, omit the update, add the
   17 initial bits and pay for the remaining literals. This separate
   alternative is necessary even if the all-literal ending loses a
   scalar comparison at its own position.
3. If p is below L, also admit the next literal by recursing at
   (i + 1,p + 1). Its price is already included in the extended
   pending count. Reduce the union with [exact continuation
   dominance](FSEGap.md). Preserve an entry for every undominated
   alternative. A cost tie can hide different future advantages.
4. Fill rows from right to left. Every match consumes at least three
   bytes, so a match's continuation row is already complete. At
   the requested starting position compare the all-literal parse too.

[Entry semantics](../RCompress/Spec/ZstdEntry.lean) store the token head,
a shared literal-tail position and a label. The proof recovers
the final literal residue from the original input. `Row.sound`
establishes legality and accurate pricing. `Row.covers` quantifies
over **all** admitted nonempty continuations. [solve_ok](../RCompress/Algorithms/ZstdRows.lean)
proves these conditions by induction over the remaining literal
allowance. [optimal](../RCompress/Algorithms/ZstdTable.lean) proves
global minimality by a second induction over the backward table.
[exact_min](../RCompress/Formats/Zstd/ExactSource.lean) identifies the
full-depth result with the independent score oracle.

An initial prototype stored the cache behind a function. The generated
Lean code constructed the span array on each query. The revision
passes an explicit array. Its lookup theorem is `cached`. All 22
prefix outputs of the first two test configurations were checked for
byte equality after this change. A future implementation should inspect
setup counts independently of graph correctness.

## From exact bits to approximate bytes

A compressed trial with at least one match and nonuniform literal pool
has length

```text
floor(score / 8) + literal header + sequence count header + 2.
```

The two fixed bytes are the table mode and the extra byte in the
reverse-stream finish formula. A trial that beats the plain alternative
must have a raw literal pool and a nonempty sequence list. See
[the origin argument](ZstdPrices.md). This gives a lower bound of
floor(score / 8) + 4 for such a trial. For any trial the upper bound
is this value plus the following function of block length N.

| N | Maximum extra bytes |
|---:|---:|
| 0–31 | 0 |
| 32–383 | 1 |
| 384–4095 | 2 |
| 4096–97535 | 3 |
| 97536–131072 | 4 |

The literal header grows at 32 and 4096 literals. The sequence count
header grows at 128 and 32,512 sequences. There can be at most N/3
sequences. [byte_bounds and wire_bound](../RCompress/Cost/ZstdExact.lean)
lift the resulting envelope to all blocks in a frame at the selected
width B. If the minimum score is no larger than a comparator's, the
new frame occupies at most its **explicit-offset** wire size plus K
times the table entry at B, where K is the number of blocks. For
full search B below 32 gives exact wire optimality in that profile.
For large B this is an additive four-byte bound per block, improving
on a multiplicative guarantee. All comparisons require the same
block partition. No result here claims a global minimum over repeat
assignments, adaptive block partitions, or new entropy tables.

**Header threshold counterexample.** On [39 specific bytes](../RCompress/Experiments/HeaderThreshold.lean),
the globally price-minimal parse costs 277 bits with 32 literals.
A 278-bit parse has only 30 literals. The longer bit count fits in
the same number of whole bytes before the header. The shorter header
saves a byte. The kernel checks both expansions, the selected parse,
and 42 versus 41 complete block bytes against the independently
defined wire oracle. The one-byte allowance is necessary here.

## Resource controls

The explicit graph has a chain depth D and match cap U. The
[work model](../RCompress/Cost/ZstdRows.lean) counts the match
proposals made by literal recursion. Each start j can appear in
min(j,L) + 1 searches. A match length contributes at most four
proposals, one with a literal ending plus up to three stored suffixes.
`charge_limit` gives at most 4NU(L + 1) match proposals. Each literal
step contributes at most three additional candidates. Each admission
uses at most three rejection and three removal tests. Span construction
costs O(NDU + S) for S buckets. In a model with constant-cost table
access and these fixed alphabets the resulting bound is
O(S + NDU + N(L + 1)(U + 1)). This is a costly reference algorithm.

The backward table has N + 1 rows and at most 3(N + 1) nonempty
entries in total. The bound excludes token lists, cached spans, the
input and transient proposals. In a nonsharing representation a
stored parse can have up to N tokens. The reference stores only the
nonliteral-ending head, with persistent sharing of match suffixes.
The literal recursion can be as deep as min(N,L) + 1. Full search
at large block sizes is a mathematical option. Neither this proof nor
the prefix experiments establish that a full-size block will fit
every execution environment.

Limiting p to a small constant can exclude useful parses. For example,
on the 2,048-byte asyoulik.txt prefix, L = 32 selects raw storage with
a 2,057-byte frame. [LiteralHorizon](../RCompress/Algorithms/LiteralHorizon.lean)
computes L as the largest preceding literal count in a known feasible
comparison parse. It proves this is the smallest sufficient L for
that parse. The guided solver pays for the [estimated search](ZstdPrices.md)
and then optimizes the exact bits in the same indexed graph. Its
frame with repeat repricing is 1,502 bytes on that prefix. This
is a per-input guarantee of feasibility and nonincreasing **bit
score**. It is not a constant bound on L.

## Experiments

[The exhaustive binary study](Data/ExactWords.csv) covers all
131,071 inputs through length 16 and 20,404,941 legal parses. The solver
matched the minimum bit score and the selected wire oracle throughout.
Against the earlier additive price, 28,072 paths changed, 18,120 won on
bits and 268 won on bytes. Those 268 exactly recover the earlier
[observed losses](Data/PriceOracle.csv). The largest bit saving was
three. The tested initial rows never needed more than two records.
The [three-winner example](FSEGap.md) concerns a different constrained
menu and still rules out two as a general bound.

The [full-member comparison](Data/ExactFrames.csv) uses 4,096-byte
blocks, S = 4,096, D = 16 and U = 128 for both the estimate and the
guided solver. Explicit totals fall from 1,217,663 to 1,216,295 bytes.
After alias optimization they fall from 1,175,663 to 1,174,946.
The overall saving conceals a loss on kennedy.xls. Its explicit size
drops by 91 bytes but its repeat-optimized result **grows by 588 bytes**.
The objective that chose the matches does not include the future value
of repeated distances. All 44 complete streams passed both decoders.

The [prefix report](Data/ExactRows.csv) compares fixed and adaptive
literal limits on each member's first 2,048 bytes. The columns labeled
estimate and exact bits both use the actual score on their respective
parses. The `once` column counts proposals if match computations at each
j were reused. The `repeated` column charges every visit. For alice29.txt,
the guided solver makes 370,122 proposals from 8,191 distinct
position-local possibilities, saving two explicit bytes. The ptt5
prefix is uniform, so the winning wire format is already plain RLE.
This is useful negative evidence for a bypass before parsing.

Tests compare 2,044 search problems against 3,920 admitted alternatives,
including single-bucket collisions, zero depths, small match lengths
and zero or short literal limits. External vectors include full search
at widths 64 and 256 on each prefix and both guided alias settings.
External codec use is limited to byte recovery. There are no hardware
timing results.

## Reproduce

Follow the [public corpus protocol](Corpus.md), then run these commands
from the repository root. The full binary sweep is intentionally much
larger than the CI suite. It evaluates the earlier wire oracle as well
as scoring every legal path.

```bash
set -euo pipefail
lake build
lake test
lake exe RowStudy --search
.lake/build/bin/BitStudy 16 > .research-cache/exact16.csv
cmp .research-cache/exact16.csv Research/Data/ExactWords.csv
.lake/build/bin/RowStudy .research-cache/corpus/*.head > .research-cache/rows.csv
cmp .research-cache/rows.csv Research/Data/ExactRows.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
checkFrame() {
  "$v" unzstd 1100000 < "$2" | cmp - "$1"
  zstd -qdc < "$2" | cmp - "$1"
}
for f in *.head; do
  for b in 64 256; do
    "$v" zstd-exact direct "$b" 131071 131071 131072 < "$f" > "$f.full-$b"
    checkFrame "$f" "$f.full-$b"
  done
  "$v" zstd-exact priced 4096 16 32 128 < "$f" > "$f.fixed"
  checkFrame "$f" "$f.fixed"
done
for f in *.head *.bin; do
  for mode in direct priced; do
    timeout 600 "$v" zstd-estimate "$mode" 4096 16 128 < "$f" > "$f.base-$mode"
    timeout 600 "$v" zstd-exact "$mode" 4096 16 auto 128 < "$f" > "$f.guided-$mode"
    checkFrame "$f" "$f.base-$mode"
    checkFrame "$f" "$f.guided-$mode"
    wc -c "$f.base-$mode" "$f.guided-$mode"
  done
done
```
