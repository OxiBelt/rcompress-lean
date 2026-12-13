# Exact recent-distance scheduling at fixed prefix prices

The [recent-history study](BrotliRecent.md) identifies the available
slots at every phrase boundary and a complete menu for each one.
This layer selects a path. It also demonstrates why choosing the
cheapest available action before considering the suffix can fail.

## Contract and objective

Fix the local LZ phrases, ordinary distance parameters, initial
history and symbol prices. The [price specification](../RCompress/Spec/Tariff.lean)
permits nonnegative integer costs, an unavailable symbol and an
available zero-bit word. Charge each packet its command price, all
extra bits and its distance price if it emits that symbol. A hidden
distance and the ignored terminal copy have no distance event.
Inserting a fixed list of bytes at fixed prices costs the same along
all paths. No constraint is placed on the final recent history.

The exactness theorem compares with the independent legal spelling
relation from the [indexed writer](BrotliPhrases.md). It covers every
legal alternative under [RFC 7932 §§4–5](https://www.rfc-editor.org/rfc/rfc7932.html#section-4)
in that local-copy scope. A terminal band representative preserves
the tag and all charged widths. If no path can be coded in the
available alphabet the general solver returns none. Freezing the
books of a valid initial plan guarantees at least its own path.

## Two passes

1. Start in slot 7. Follow the deterministic common history and
   three capped counters, appending each pre-phrase state and
   phrase to a reversed list. This is independent of all prices.
2. Start the suffix table with cost zero in every slot. Traverse
   that list in reverse phrase order. For each live slot i, enumerate
   feasible spellings. Recover the exact next slot j and minimize
   packet cost plus the suffix cost at j. Skip unavailable prices
   and suffixes. Retain a chosen packet and suffix witness.
3. Read slot 7 of the first row. Resolve equal-cost offers by the
   first entry in the verified menu. The proof of optimality only
   requires the value. Experiments retain the actual chosen trace.

[RecentStep](../RCompress/Algorithms/RecentStep.lean) proves
realizability, dominance and coverage of one row. [RecentFold](../RCompress/Algorithms/RecentFold.lean)
proves the two-pass implementation equal to the recursive dynamic
program. A length-m input creates m forward frames. A cost row has
eight cells. The live slot count V is at most 8m and the menu bound
is 6V+272. There is extra work to check each row's eight guard bits.
One implementation can store only two rolling rows of costs and
a compact choice plus successor for each visited slot. The Lean
implementation shares immutable list suffixes and keeps a linear
frame list. The row bound excludes reconstruction storage.

## From prices to actual bytes

[Freeze](../RCompress/Algorithms/Freeze.lean) reads the transmitted
books and prices every active index, even if the original stream
never emitted that index. Activating a symbol in a different book
is outside this optimization. [FrozenCost](../RCompress/Cost/FrozenCost.lean)
relates the cost judgment to the actual word lengths. [FrozenPlans](../RCompress/Cost/FrozenPlans.lean)
rebinds the encoder to the parsed words, keeping the three transmitted
headers identical. [FrozenOptimum](../RCompress/Cost/FrozenOptimum.lean)
proves that the revised plan is feasible and minimizes the complete
unpadded price over every suitable plan for the same parse, parameters
and header bits. The rounded byte price follows by monotonicity.

[Alternation](../RCompress/Algorithms/Alternation.lean) then trains
on the revised packets. Compare the new books against the retained
fixed-book result. Continue only on a strict decrease in complete
bit cost, or stop at the chosen pass limit. More passes cannot
increase price. With an initial cost of P, P steps suffice for a
fixed point in price because costs are nonnegative integers.
Equal-price transitions might open future opportunities. This
procedure stops on them. It has no global joint optimality claim.

## A strict greedy reversal

[PushWitness](../RCompress/Experiments/PushWitness.lean) fixes a
14-byte source of 0x41, a 16-bit window, default distance controls,
and two copies of length two. Before the first copy insert ten
bytes. The distances are four and eleven. The command alphabet has
one-bit words for tags 128 and 256. The active distance widths are
2,4,2,3,4 at indices zero through four and 2 at index 17.

| Policy | First action | Second action | Costs | Total wire |
|---|---|---|---:|---:|
| Local | Zero, hold the registers | Tag 1 for eleven | 5 + 5 | 121 bits, 16 bytes |
| Exact | Tag 17 plus one extra bit, push four | Tag 2 for eleven | 6 + 3 | 120 bits, 15 bytes |

Pushing four moves eleven to a cheaper code. Both complete streams
are checked against the bit grammar and output relation. The kernel
also verifies the selected path and the 15-byte lower bound against
every fixed-header rival. The [send checker](../RCompress/Spec/SendCheck.lean)
certifies the symbol lists by reading the transmitted words.
This is a scheduling witness. An unconstrained writer can exploit
the constant source differently.

## Independent evidence

[DistanceStudy](../DistanceStudy.lean) enumerates every one of 704
command tags, checks the covered ranges and tries each explicit
distance symbol. For long distances it calculates an extra value
from the band's minimum and slope and checks it with the forward
resolver. This avoids the encoder's inverse band calculation,
short-selector generator and slot representation. It enumerates
the resulting path costs without merging. The prices include
unavailable and zero-cost words. The short synthetic inputs are
scheduling problems, some without sufficient byte history for
a standalone stream.

The 2,940 schedule problems gave 102,167 feasible representative
paths and 520 problems without any legal path. Every minimum or
failure matched. The [corpus evaluation](Data/DistanceSchedule.csv)
uses the [same parses](BrotliRecent.md), starting with either all
numeric distances or the first-alias policy and depth-swept books.
The following totals count each file six times, once per fixed
parse. Treat them as paired comparisons on 66 problems.

| Starting plan | Starting bytes | One frozen pass | Guarded result | Passes attempted | Re-training won | Re-training lost |
|---|---:|---:|---:|---:|---:|---:|
| Numeric | 4,857,459 | 4,857,446 | 4,857,437 | 90 | 16 | 6 |
| Recent | 4,273,791 | 4,272,953 | 4,272,386 | 191 | 91 | 12 |

No sequence reached the eight-pass limit. The longest needed
seven including the stability check. On ptt5 with minimum match
three and depth one, pass two with recent initialization found a
504,639-bit fixed-book result. Re-training would have increased the
price by 18 bits. Conversely, clinging to the initial book forever
would lose the strict wins in the table.

[The frontiers](Data/DistanceFrontier.csv) retain 183 of 694
alternatives. Within each source, minimum match and depth, minimize
bytes, scheduling passes and subsequent book fits. One fit means
recomputing all three books. Both seeds are assumed available.
Their initial discovery costs and the price differences between
individual transitions are outside this comparison. All intermediate
attempts are retained, including rejected re-training.

On the default 11-file population at minimum match four, depth
eight, WBITS 22 and 65,536 slots, recent initialization took
691,366 bytes. The frozen result took 691,291 and guarded passes
691,245. Gains are modest relative to the number of candidates
evaluated. No hardware-performance result is implied.

## Replay

Prepare the [corpus](Corpus.md), then run the following from the
root. The two new bridge modes operate on the same nonempty
single-meta-block scope as the indexed writer.

```bash
set -euo pipefail
export LC_ALL=C
lake build DistanceStudy Vectors
exe=.lake/build/bin/DistanceStudy
v=.lake/build/bin/Vectors
$exe --oracle
$exe --vectors .lake/push-vectors
for f in .lake/push-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/distance-part.csv
    if [ "$first" = yes ]; then head -1 .lake/distance-part.csv; first=no; fi
    tail -n+2 .lake/distance-part.csv
    for mode in br-frozen br-passes
    do
      if [ "$mode" = br-frozen ]; then
        $v br-frozen < "$f" > .lake/dist.br
      else
        $v br-passes 8 < "$f" > .lake/dist.br
      fi
      brotli -dc .lake/dist.br | cmp - "$f"
      $v unbr 1100000 < .lake/dist.br | cmp - "$f"
    done
  done
} | cmp - Research/Data/DistanceSchedule.csv
$exe --frontier Research/Data/DistanceSchedule.csv | cmp - Research/Data/DistanceFrontier.csv
```

Brotli CLI 1.2.0 decoded both witnesses and all 22 complete
file encodings. The independent Lean decoder also recovered every
complete source. A port should preserve the distinction between
unavailable and free symbols, the two different zero-tag forms,
the ignored terminal length, and the comparison before adopting a
retrained book. Keep exact consumed-bit and suffix checks even
when two paths round to the same number of bytes.
