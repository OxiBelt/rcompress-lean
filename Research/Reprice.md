# Repricing DEFLATE paths under learned trees

[Bit-optimal Lempel–Ziv parsing](https://arxiv.org/abs/0802.0835) and
[iterative price refinement in Zopfli](https://github.com/google/zopfli/blob/master/src/zopfli/squeeze.h)
are prior art. The research question here is how to retain one
candidate per length under arbitrary learned distance prices, prove
that forbidden codes never escape a strict pass, and separate the
different optimality claims. The parser and proofs use the independent
[byte-copy relation](../RCompress/Spec/LZ.lean) and
[DEFLATE wire model](Deflate.md).

## The distance inversion

A match at distance d with longest common prefix u supports every
length from 3 to min(u,258). For a fixed tree pair its charge splits
into L(length) + D(distance). Both terms include extra bits. D can
decrease with distance. [A kernel-checked example](../RCompress/Experiments/PriceTrap.lean)
uses two previous zeros, three new zeros, a complete literal tree and
distance widths [2,1,2]. Keeping the nearest source discards distance 2
and costs an extra bit. A three-literal alternative costs even more.

[PriceSpans](../RCompress/Algorithms/PriceSpans.lean) sorts successful
matches by D in stable order. Keep a running maximum m starting at 2.
Each new upper endpoint u > m contributes exactly the interval
[m+1,u] and sets m to u. Every retained candidate is legal. For each
discarded candidate there is a retained one with identical length,
identical successor and no higher price. This proof quantifies over
every suffix price vector. It does not require monotone length fees.
In particular the code for length 258 needs no special ordering.

Use the [backward Bellman certificate](Shortest.md) to solve the graph.
A literal is always available in the graph. Build one 259-entry length
table and capture the widths outside the token loop. Price distances
through the proved logarithmic band formula. Use one graph shared by
the seed and all passes. A depth limit is charged before comparing
bytes, including hash collisions. A depth of 32,768 covers every
admissible match even with a single hash slot.

## Missing symbols and exploration

A trained book can lack a literal, a length or a distance. Treating a
zero width as zero cost can produce an unencodable path. For a source
of n bytes set Z = 15n + 1. Assign Z to every missing code, retaining
all extra-bit charges. An active literal costs at most 15. A copy of
length three costs at most 15 + 15 + 13 = 43. Longer copies cost at
most 48. [DynamicFees.ceiling](../RCompress/Cost/DynamicFees.lean)
bounds every supported path by 15n before the end code. A known
supported path therefore forces the minimum below Z. Conversely
any legal path priced below Z uses only active symbols. When the same
book is kept, its end code has constant price.

[DynamicPaths](../RCompress/Algorithms/DynamicPaths.lean) proves that
the frozen pass minimizes the actual body bit count over all supported
paths in the graph. At full depth the comparison covers all parses
of the original bytes with the same preset. An exploratory step can
use any natural fee instead of Z, even zero. It must learn new tables
before the candidate is admitted for serialization.

## The selection rule

1. Compute a shortest fixed-price parse. Learn the two sparse payload
   trees by [length-limited package-merge](PackageMerge.md). Describe
   them by [single-seed header refitting](HeaderRefit.md) with fuel 8.
2. In a strict step, solve at the frozen prices. Retain the old trees
   and header as one choice and train again on that same path as a
   second choice. Retain the second only on a strict bit saving.
3. In an exploratory step, solve at the trial prices, retrain and
   compare the new complete proposal with the previous state. Keep
   the previous state on a tie.
4. Score three block flags, the actual dynamic header, every token
   including its extra fields and the end code. Apply byte rounding
   only at the end. Optionally compare with the original fixed and
   stored streams, preferring stored then fixed on ties. Materialize
   only the winning payload.

[Pass proofs](../RCompress/Pipeline/DeflateReprice.lean) establish
nonincrease for any finite policy list, including free trials.
[DynamicPass](../RCompress/Formats/Deflate/DynamicPass.lean) proves
the chosen bytes are no larger than the previous three-way
[trained writer](DynamicBooks.md) at the same depth, and proves
complete DEFLATE, gzip and preset-aware zlib round trips. The strict
step can change paths even on a tie. There is no claim of convergence
to a joint optimum.

## Exact comparator and bounds

[DynamicBody](../RCompress/Oracle/DynamicBody.lean) enumerates every
valid parse independently of hash search and minimizes the cost of
its two data trees. It proves attainability by a legal dynamic header
and optimality for the **body**, including end code and extra fields,
over all paths and applicable tree pairs. The header is excluded from
that objective. Even the [exact header solver](JointHeader.md) has a
fixed pair of transmitted data width vectors as its input. The two
separate optima do not solve the full coupled block problem.

For any supported path, each fixed literal costs at most nine times
the corresponding dynamic cost. The fixed copy codes before extras
cost at most 13 against at least two. The extras are identical and
the dynamic end code costs at least one bit. The fixed fallback
therefore bounds final output by floor((9B+8)/8) bytes for any
competitor body of B bits in the graph. At full depth this includes
the joint body optimum. This conservative comparison does not pay for
a competing header and is independent of the exploration schedule.

[Resource lemmas](../RCompress/Cost/Reprice.lean) give exactly N+1
suffix entries and at most 257N price relaxations per reparse for N
bytes including history. [Candidate limits](../RCompress/Algorithms/CandidateGraph.lean)
give at most D positions inspected per byte at depth D. Each comparison
is capped at 258 bytes. A conservative implementation estimate for each
pass is O(N(258D + D log(D+1) + 257)) work with unit-cost arithmetic,
indexed byte access and stable merge sorting. The O(D) transient
candidate row and the O(N) suffix entries exclude the hash heads,
output, tokens and package-merge scratch. The bound of 15n + 4,548
before division by eight in the dynamic writer includes a conservative
4,523-bit header cap and rounding. It bounds the selected wire, not
intermediate prices for suffixes containing missing symbols. Use
checked or wider arithmetic for these prices before narrowing.

## Experiments

The [small oracle sweep](Data/RepriceSmall.csv) uses all 4,095 binary
strings of lengths zero through eleven. There are 46,795 parses. At
depth 32,768 with one slot the initial body misses the optimum on
1,996 inputs. One strict reparse with retraining misses on 1,445,
with worst gap four bits. A separate fee-two trial misses on 1,831.
It beats strict retraining on 96 and loses on 474. All prices in these
three comparisons refer to separately trained bodies. For example,
on four zeros the initial literal and copy cost six bits including the
end code. Four identical literals and their end code cost five. The
frozen tree keeps the copy cheaper. On 0000101000 a retrain changes
the complete cost from 116 to 118 bits. These two cases also run in
the [test suite](../Checks/Reprice.lean).

The [stress sweep](Data/RepriceStress.csv) varies lengths, seeds and
alphabet sizes. Of 512 inputs, 49 improve the frozen body while increasing
the complete cost after retraining. In 26 of those the new block even
exceeds the original seed. The fee-three trial beats both frozen
and retrained choices in 79 cases, but is worse than the seed in 39.
These trials are recorded before acceptance.

The [Canterbury measurements](Data/Reprice.csv) use 65,536 slots,
depth 16, one block per member and the same fixed-price seed across
the following schedules. A pass count here excludes the common seed.

| Dynamic variant | Extra searches | Extra fits | Sum of bytes | Sum of 16-lane waves |
|---|---:|---:|---:|---:|
| Seed | 0 | 0 | 706,651 | 656,633 |
| Frozen | 1 | 0 | 699,872 | 676,696 |
| Strict | 1 | 1 | 698,828 | 676,696 |
| Fee eight | 1 | 1 | 698,837 | 676,689 |
| Two strict | 2 | 2 | 697,713 | 700,746 |
| Three strict | 3 | 3 | 697,225 | 716,397 |
| Fee eight then two strict | 3 | 3 | 697,225 | 716,399 |

At equal pass count the last two schedules tied in bytes on each
member. Their bit totals differ by six. Across all inputs, the first
fee-eight trial used six tokens containing previously absent codes.
The largest wave increase came from ptt5, going from 213,407 to
268,484 for the last schedule as bytes fell from 54,211 to 51,655.
More searches and fewer output bytes can accompany greater decoder
work. No throughput inference follows.

Each input has its own frontier. Minimize padded bytes, extra graph
searches, extra pairs of payload fits with header generation, direct
copy waves with 16 lanes, and largest referenced distance. Equal
points keep both names. The history coordinate measures references,
not allocated memory. Rows named retrained and trial8 show proposals
before the acceptance check. The missing-token column applies to the
trial8 row. The remaining rows use zero as a placeholder. The counts
exclude differences in sorting, book training effort, table access
and allocation. The score does include every emitted field.

## Reproduction and handoff

Use the [public corpus protocol](Corpus.md). Run from repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe RepriceStudy --oracle 11 | cmp - Research/Data/RepriceSmall.csv
lake exe RepriceStudy --stress | cmp - Research/Data/RepriceStress.csv
lake exe RepriceStudy .research-cache/corpus/*.bin | cmp - Research/Data/Reprice.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  for mode in strict mixed best; do
    "$v" reprice "$mode" 16 < "$f" > "$f.$mode.raw"
    "$v" inflate 1100000 < "$f.$mode.raw" | cmp - "$f"
  done
  "$v" reprice gzip 16 < "$f" > "$f.reprice.gz"
  "$v" reprice zlib 16 < "$f" > "$f.reprice.zz"
  gzip -dc < "$f.reprice.gz" | cmp - "$f"
  pigz -dc < "$f.reprice.zz" | cmp - "$f"
  "$v" gunzip 1100000 < "$f.reprice.gz" | cmp - "$f"
  "$v" unzlib 1100000 < "$f.reprice.zz" | cmp - "$f"
  for mode in strict mixed; do
    { head -c 10 "$f.reprice.gz"; cat "$f.$mode.raw"; tail -c 8 "$f.reprice.gz"; } |
      gzip -dc | cmp - "$f"
  done
done
```

The two raw modes, the three-way selection and both wrappers passed
Lean decoding. GNU gzip and pigz passed the corresponding external
checks. The selected raw stream matched the mixed dynamic stream on
this corpus. A second run after tightening the exclusion price
from 48n+1 to 15n+1 checked the same wire bytes and reports.

For a future implementation keep the old tree and header alive until
the new price is known. Never emit using the exploratory tariff.
Preserve input order for equal distance prices, process retained
lengths in ascending order and let the literal win an equal score.
Test near-window boundaries, presets and long runs. Inspect how many
full common-prefix scans recur across passes before deciding whether
to cache candidates or defer those scans. Allow an application to
choose its own search budget and decoder constraints.
