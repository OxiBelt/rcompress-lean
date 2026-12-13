# Exact terminal exchanges for Zstandard literal trees

## Why this search space

The [four-symbol oracle](LiteralTrees.md) found section losses when the
payload-optimal tree used a longer description. The inferred final leaf
has no explicit weight. The last two explicit weights have no transition
charge in the [two-state serializer](WeightBank.md). This distinguishes
three terminal indices from all earlier ones.

Here a move transposes one active charged index with one active terminal
index of **different** width. The exact search covers every such single
transposition of the trained tree. It also retains the storage, reuse and
original trained candidates. The optimization target is the current
section's byte count. It neither changes the Kraft shape nor searches
over dummy leaves, multiple exchanges or general FSE distributions.

## Construction

Let `L` be the width vector length and `p = max(0,L-3)`. Pair
`i < p` with `p <= j < L`. Let their widths be `u` and `v`.
[Exchange](../RCompress/Algorithms/Exchange.lean) proves permutation,
invariance of support and capacity, and recoverability of the highest
leaf. It constructs the changed book only after validity is established.

For a lane with bit count `B` and counts `a` and `b` of the two
symbols, its new bit count is

```text
B' = B + v*a + u*b - (u*a + v*b)
```

Add the new terms before unsigned subtraction. There is no underflow
on the proved domain. The [price identity](../RCompress/Cost/ExchangePrice.lean)
and [lane summary](../RCompress/Algorithms/LaneDeltas.lean) justify one
or four separate evaluations of `floor(B'/8)+1`, with six additional
bytes for four streams. Pooling lane counts would lose byte phases.
The arithmetic stays below 32 bits for the current block and depth caps.

The charged weight list is exactly the first `p` widths mapped through
the depth-dependent conversion. The transfer changes just one entry.
Equal width pairs produce equal charged histograms. The direct spelling
length is fixed, and both the six-table rule and dense training see
identical histograms. Their serialized bytes can differ, yet their
lengths agree. [ExchangeClass](../RCompress/Cost/ExchangeClass.lean)
proves this for the actual serializer, including state initialization,
count headers, rounding and the weight tag.

At a fixed terminal index omit the terminal width itself from the
ordered set 1 through 11. Use a zero-based slot of `u-1` when
`u < v` and `u-2` otherwise. Add `10*(j-p)`. Keeping the least
stream price per slot therefore preserves a minimum for each width
pair at that index. [Buckets](../RCompress/Algorithms/Buckets.lean)
proves range-conditional coverage, containment and length bounds for
a generic array reduction. [ExchangeSet](../RCompress/Algorithms/ExchangeSet.lean)
proves the key range, collision property and complete move enumeration.
At most 30 slots suffice, even with 759 possible pairs.

## Two rejection tests

Moving one charged value changes the transition bill of a fixed table
by at most four bits. The old trained table is optimal for its
transition bill. Evaluating the new winning table on the old histogram
therefore bounds any transition improvement by four bits. After
rounding, this can save at most one byte. Count descriptions cost
between six and eight bytes. The direct alternative is unchanged.
Thus the complete weight description can improve by at most three
bytes. This relies on the positive dyadic class. Reprove it before
changing the serializer.

* Globally, the trained tree minimizes total payload bits. A single
  stream cannot shrink after exchanging widths. Four streams can save
  at most three bytes by redistributing terminal bit phases. If the
  fresh quote trails the current winner by at least three or six bytes
  respectively, skip all moves.
* For each surviving slot use its exact stream cost. If even a
  three-byte tree saving cannot beat the current winner, omit the
  tree evaluation. Ties preserve the existing offer.

[ExchangeFilter](../RCompress/Cost/ExchangeFilter.lean) proves
dominance and the per-slot gate. [ExchangeEngine.agrees](../RCompress/Algorithms/ExchangeEngine.lean)
proves equality in size with exhaustive rescoring via the original
proposal engine. Ties need not select the same tree as enumeration.
[ExchangeGate.run_eq](../RCompress/Algorithms/ExchangeGate.lean)
shows that the global skip preserves the reduced engine's complete
offer, including the next tree. The real declaration names are under
`RCompress.Zstd.Huffman.Exchange`.

## Evidence and costs

The [independent checks](../ExchangeStudy.lean) exercise 256 generated
pools at lengths 128, 1,023, 1,024 and 2,048. The implementation and
full rescore agreed on section bytes for every pool. There were 24
strict local wins, with largest saving two bytes.
[Deterministic results](Data/ExchangeOracle.csv).

For the [Canterbury workload set](Corpus.md) evaluate two parsers
(all literals, or bounded greedy with depth 16 and a hash table the
size of the block cap) at caps 512, 4,096 and 32,768. Price each pool
independently with no prior book. This isolates the cost of a section.
These counts are separate from frame-level measurements.

| Diagnostic across the 66 workloads | Count |
| --- | ---: |
| Pools including empty and uniform | 12,564 |
| Nontrivial pairs before the global gate | 912,290 |
| Pairs needing stream prices | 719,876 |
| Occupied slots after grouping | 116,534 |
| Additional tree prices needed | 56,112 |
| Pools with a smaller section | 965 |
| Total section bytes saved | 987 |

[Per-workload counters](Data/Exchange.csv) and
[per-workload Pareto flags](Data/ExchangeFrontiers.csv) preserve the
tradeoffs. The comparison minimizes section bytes, fresh training jobs,
logical exchange stream prices and additional tree prices. It counts
one logical price per pair, excluding repeated evaluations in a bucket
comparison. Work to collect and render the diagnostics is excluded.
The exhaustive control evaluates every pair by the original writer.
The reduced option survives on 51 of 66 frontiers. A few bytes rarely
justify tens of thousands of extra prices on their own. No comparison
of CPU throughput follows from these counts.

The reduced schedule uses at most four histograms of at most 256
entries, plus at most 30 active slots. The Lean proof of concept
materializes the input list of up to 759 pairs and canonical lists.
Future implementations can stream the pairs through the independent
bucket fold. Conditional on indexed counters and a fixed width cap,
stream repricing takes constant work per pair, with linear cost to
summarize the observations. One can avoid rescanning the lane data
per trial. Only the finalists need new description prices. The cost of
writing the chosen block and constructing the initial tree is separate.

## Negative result on reuse

Take two blocks of length 36. The first has a zero, two ones, 32 twos
and the byte 120. The second has 34 ones followed by two and 120.
Keep all literals. Ordinary training spends 34 then 13 section bytes.
The exchange spends 33 then 17. The individually smaller fresh section
causes a larger treeless section on the next block. The complete frames
are **61 and 64 bytes**, respectively. Both decode correctly in Lean and
Zstandard CLI 1.5.7. Local dominance cannot justify a whole-frame claim
when the resulting states differ.

The same external decoder and the Lean decoder agreed on another
18 frames using the three files and caps in [LiteralTrees](LiteralTrees.md)
with modes `exchange` and `exchange-only`. For instance, greedy
`fields.c` at cap 256 decreased from 7,385 to 7,383 bytes, and the
same parser at 4,096 retained 4,390. Keep the global tree replacement
decision separate from local candidate pricing.

## Reproduction

```sh
lake build ExchangeStudy Vectors
tool=.lake/build/bin/ExchangeStudy
"$tool" --oracle | cmp - Research/Data/ExchangeOracle.csv
"$tool" --frontier Research/Data/Exchange.csv | cmp - Research/Data/ExchangeFrontiers.csv
LC_ALL=C "$tool" .research-cache/corpus/*.bin | cmp - Research/Data/Exchange.csv
"$tool" --reversal > .research-cache/reversal.bin
for mode in trees-only exchange-only
do
  .lake/build/bin/Vectors zstd-code "$mode" 36 0 < .research-cache/reversal.bin > .research-cache/choice.zst
  zstd -qdc .research-cache/choice.zst | cmp - .research-cache/reversal.bin
  wc -c < .research-cache/choice.zst
done
```
