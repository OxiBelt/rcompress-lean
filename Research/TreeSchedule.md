# Optimal scheduling of literal tree replacement

## Problem

The [terminal exchange experiment](TreeExchange.md) produced a legal
two-block regression. A local section winner can be expensive to
reuse. Consider an entire fixed partition, one block-local parse per
block and explicit offsets encoded with the predefined sequence tables.
The frame has the window and header of the [group encoder](ZstdGroups.md).
At a block boundary, the choice of the literal book is the only part
of the inherited decoder state that affects the options or prices in
this model. The proof still threads all decoder state.

A hold retains that book. It chooses the cheaper of a plain block and
a compressed block whose literal section uses storage, RLE or treeless
Huffman coding. An install emits a supplied fresh tree. It may make
the current block larger. A legal install depends on the current pool
and fresh book alone. Future reuse depends on the emitted tree.
These are the state transitions of
[RFC 8878 §3.1.1.3.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.3.1).

The choice is optimal over the listed actions at these boundaries.
It does not jointly optimize parses, offsets, block cuts, sequence
tables, dictionaries, or unlisted literal trees. In particular, the
local 30-slot reduction is exact for current-section bytes. Using only
its winner as an extra menu entry can omit a better tree for future
blocks. No dominance over all possible future states is assumed.

## Factorization

For block `i` let `h_i(s)` be the cost to hold state `s` and
`A_i` the finite list of installations. Each installation has a cost
`c(a)` and replacement state `t(a)`. All costs include the full
three-byte block header. The final frame adds six bytes.

```text
D_n(s) = 0
R_i    = min over a in A_i of (c(a) + D_(i+1)(t(a)))
D_i(s) = min(h_i(s) + D_(i+1)(s), R_i)
```

An empty installation menu has no replacement minimum. The encoder
breaks ties by holding. Compute `R_i` once per boundary because it is
independent of `s`. The remaining state-dependent recursion is a single
chain of holds. A trace records the number of initial holds and a list
of replacements, each paired with the number of following holds. A
hold increases a counter. Only replacement creates a list node. The
trace does not go on the wire. Literal bytes and block bodies are
rendered through deferred writers only when the chosen trace needs them.

* [Retention](../RCompress/Spec/Retention.lean) gives the independent
  path relation, an exhaustive enumerator, prices and replay.
* [RetentionDP](../RCompress/Algorithms/RetentionDP.lean) proves path
  validity, exact price, bounded trace count and global optimality
  against the relation and enumeration.
* [RetentionWork](../RCompress/Cost/RetentionWork.lean) counts the
  eager hold-price calls during compilation and initial query. With
  zero-based indices there are exactly
  `n + sum_i |A_i|*(n-1-i)`. For at most `m` entries per block the
  bound is `n + m*n*(n-1)/2`. The bound is attained when all menus
  have size `m`. There are `n` stages and at most `n` trace marks
  per query. Suffix sharing allows a compact retained schedule. These
  bounds exclude allocator overhead, temporary alternative lists, and
  the hold calls used for final replay.
* [ScheduleSeeds](../RCompress/Formats/Zstd/ScheduleSeeds.lean) checks
  support and field limits. If a single stream would overflow, a new
  book may use four streams even for a small input. The local
  size-only rejection rule does not apply to a future installation.
* [ScheduleRow](../RCompress/Formats/Zstd/ScheduleRow.lean) proves each
  transition correct for every history, prior sequence table and
  repeat-offset state. A fresh payload above 128 KiB is excluded.
  A book lacking any needed byte is ineligible. For holds, a plain
  block preserves all state. An accepted compressed block uses the
  appropriate sequence transition, including zero sequences.
* [ScheduleFrame](../RCompress/Formats/Zstd/ScheduleFrame.lean)
  connects every legal schedule to complete frames of the predicted
  size. It proves round trip in both distance profiles and byte
  minimality among the candidate paths.
* [ScheduleBound](../RCompress/Cost/ScheduleBound.lean) proves a
  whole-frame bound against the ordinary explicit-offset encoder with
  raw/RLE literals. With a two-entry menu there are at most `n²`
  eager hold-price calls.
* [ScheduledMenus](../RCompress/Algorithms/ScheduledMenus.lean) proves
  that the optimizer is at least as good in bytes as immediate selection
  from the same menu. Adding options cannot increase the optimum.

## Experiments

Modes below share the given parser. The direct-offset constraint is
important when comparing to the other Zstandard studies.

| Mode | Meaning |
| --- | --- |
| local | Choose the cheapest next block in the pair menu |
| trained | Optimize over a newly trained tree per varied pool |
| pair | Add the best strict local terminal exchange if it exists |
| global | Add a book trained on all original bytes to the pair menu |

A short oracle uses every triple from six independently specified
six-byte blocks. For all 216 inputs, enumerate all 4,906 legal paths
in total. Serialize each, compare actual lengths and decode in Lean.
Optimizing the augmented menu strictly improved nine inputs. All nine
paid more on the first block. For three repetitions of
`[0,1,0,1,0,1]`, local selection spends 9, 9 and 9 bytes.
The optimizer spends 10, 8 and 8. Including the six-byte frame header
this is 33 versus 32. For the earlier reversal the results are
64 local, 61 trained, 61 pair and 60 global. Zstandard CLI 1.5.7
decoded all eight witness frames.

[Schedule.csv](Data/Schedule.csv) reports 66 workloads across the
eleven [Canterbury](Corpus.md) inputs, identity and greedy parsers,
and 4,096, 32,768 and 131,072 byte caps. Greedy uses depth 16 and
`min(cap,65536)` slots. Pair improved on local in seven workloads.
Global improved on pair in fifteen.

| Workload at cap 4,096 | Local | Trained | Pair | Global |
| --- | ---: | ---: | ---: | ---: |
| kennedy.xls, greedy | 342,064 | 341,175 | 341,175 | 341,175 |
| plrabn12.txt, identity | 281,534 | 281,586 | 281,534 | 278,458 |

On the first workload the pair schedule needs 37,048 eager queries
versus 252 for immediate selection. On the second workload the
global schedule needs 17,418, with only one actual installation.
Those figures motivate caching common books and pruning suffix
queries with sound lower bounds. A query can scan a whole literal pool.

The per-workload frontier minimizes bytes, logical hold-price queries,
accepted menu entries, stage count and input lookahead. Installations
are also reported. Immediate selection can operate after one block.
The offline optimizer waits for the full frame. These are algorithmic
lookahead bounds, with the experimental driver retaining the input.
Frontier counts in table order are 66, 59, 28 and 15. Ties are retained.
Logical menu counts do not charge failed support checks, training,
or the extra exchange work inside a menu. The frontier is conditional
on these metrics. There is no native throughput conclusion.

## Reproduction and handoff

```sh
lake build ScheduleStudy ExchangeStudy Vectors
tool=.lake/build/bin/ScheduleStudy
"$tool" --oracle
"$tool" .research-cache/corpus/*.bin | cmp - Research/Data/Schedule.csv
"$tool" --summary Research/Data/Schedule.csv
"$tool" --tiny > .research-cache/tiny.bin
.lake/build/bin/ExchangeStudy --reversal > .research-cache/reversal.bin
for mode in local trained pair global
do
  .lake/build/bin/Vectors zstd-schedule identity "$mode" 36 0 \
    < .research-cache/reversal.bin > .research-cache/schedule.zst
  wc -c < .research-cache/schedule.zst
  zstd -qdc .research-cache/schedule.zst | cmp - .research-cache/reversal.bin
done
```

Use width 6 for the tiny input. The bridge also accepts parsers
`greedy` and `dp`. Lean and the external CLI decoded all 72 combinations
of the four modes, three parsers, caps 256 and 4,096, and the three
inputs from [LiteralTrees](LiteralTrees.md) with search depth 16.
The six larger local, pair and global frames from the two highlighted
workloads also matched in the external CLI.

For an independent implementation, separate literal-pool summaries
from sequence prices. Preprice the explicit sequence section once per
block. Cache the outgoing book and suffix trace for each chosen
replacement. Materialize only the selected offers and patch the last
flag according to the fixed cut list. A block can be compressed even
if its size exceeds the plain alternative. Reject it only on a genuine
format or resource limit. Preserve the choice of incoming book when
holding. Using repeat-aware pricing inside this recurrence would
invalidate replacement independence unless those effects are included
in the state or separately proved invariant.
