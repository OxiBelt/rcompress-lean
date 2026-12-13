# How early can a Brotli encoder commit a packet?

The [eight-slot optimizer](BrotliSchedule.md) makes a forward pass
and a backward pass. This experiment tries to release packets before
the end of the forward pass, preserving its exact minimum bit count.
Inputs are fixed feasible phrases, one distance configuration and
unchanging symbol prices. Symbols may be absent. Any ending recent
history is acceptable. The main results are a sufficient condition
for safe release and an obstruction to *any* exact early decision,
even if the encoder knows the original bytes and their length.

## Stop at a history shared by every path

Let a boundary mean that all legal packet sequences for the prefix
end at the same recent tuple r. Split any complete path at this
point. Each half incurs its own additive cost. The suffix starts at
r independently of the choice of prefix, so a minimum for the
prefix followed by a minimum for the suffix attains the whole
minimum. Infeasibility of either half rules out the whole path.
[ScheduleJoin](../RCompress/Spec/ScheduleJoin.lean) proves both
directions against the spelling and charge relations.

The common tuple need not be unique in the representation. Several
live masks could coincide in value. We use a sufficient test that
works without tuple comparisons. When the [shape](BrotliRecent.md)
has three zero counters, only slot 7 is reachable. It names the base
tuple. Reset the local starting state to that tuple. The
[boundary proof](../RCompress/Spec/ScheduleCut.lean) applies even if
some prices are unavailable because the shape was built over a
superset of those paths.

1. Keep the pre-phrase live state and a reference to each pending
   phrase in reverse order. Advance the state with the 24-row
   transition table. Test for three zero counters.
2. At success, evaluate just those frames backwards with unconstrained
   ending cost zero. Emit the best packet sequence from slot 7 and
   reclaim the frames. Keep the common tuple, not an initial default.
3. At EOF solve any remainder, allowing all its ending states.
   A single frame only needs slot 7. The
   [compiled shortcut](../RCompress/Algorithms/SoloCut.lean) has
   an equality proof for all pending states, even unreachable ones.

[OnlineSchedule](../RCompress/Algorithms/OnlineSchedule.lean)
proves an invariant after every prefix. Concatenating the committed
part and the unresolved part recovers exactly that prefix, the
committed result is already optimal at a boundary, and the pending
frames represent the remainder from the boundary state.
[OnlineProof](../RCompress/Cost/OnlineProof.lean) plugs any such
solver into the same verified frozen-header pipeline and proves price
agreement. The theorem leaves tie breaking open.

## What is bounded

Three consecutive changes of requested distance flush all older
ambiguity. Count each copy equal to the current most recent distance
as R and each terminal literal-only phrase as T. The recent head
always equals the previous requested distance, initialized to four
for a normal stream. In any prefix the number of frames retained
*after* possible release is at most 3R + T. Thus the working peak
including the current incoming frame is at most 3R + T + 1 and at
most the number of phrases. The potential adds two if the newest
counter is positive, one if only the prior of the two is positive,
and zero otherwise. A distance change consumes a unit of potential
or releases all frames. The machine-checked cases cover every shape.
See [DelaySlots](../RCompress/Cost/DelaySlots.lean) and
[RegionDebt](../RCompress/Cost/RegionDebt.lean).

For n phrases, charge one row position for a singleton region and
eight per frame otherwise. Count a tested but disabled slot as one.
A credit of four per equal distance suffices to cover its own
position and the next three changes. A terminal receives one.
[RegionWork](../RCompress/Cost/RegionWork.lean) proves the metered
cursor agrees with a separate shape scan, supplies a tail-recursive
counter and proves

    n ≤ cells ≤ min (8n) (n + 28R + 7T).

With initial head four, distances 4, 5, 6, 7 require 32 cells.
Omitting the first distance leaves three cells. This shows sharpness
in the dispatch model. The experiment still tests for closure once
per phrase, traverses committed packets and evaluates the same
enabled slots. Each enabled slot still has up to six copy choices or
40 terminal representatives. There is no claim of a proportional
change in execution time.

These bounds concern the scheduler after training. The executable
retains the packet output as a reversed list, then restores order.
An implementation may drain a committed region to an external sink
when solvability of the suffix is guaranteed by a valid seed.
General prices can instead fail later. Keep writes transactional if
that matters to the caller. Neither training nor match generation
is made incremental here. Equal-distance runs of length n can
retain n frames. A bound on lookahead requires an additional
hypothesis or relaxing this objective.

## An information obstruction, independent of the algorithm

Fix WBITS 16, NPOSTFIX and NDIRECT zero. Use a singleton literal
book for A and the simple three-symbol books in the following order.

| Alphabet | First leaf, width one | Second and third leaves, width two |
| --- | --- | --- |
| Commands | 0 | 129, 256 |
| Distances | 0 | 2, 17 |

Both inputs represent exactly 18 + 2k copies of byte 65. The
preselected parses insert thirteen bytes then copy two from distance
four, execute k copies of length two at distance four and finally
copy three at distance fifteen or eleven. Their phrase counts,
byte counts, books and source bytes coincide.

* The first command must explicitly name distance four. With these
  books its only choices are code zero, retaining (4,11,15,16),
  or code 17 with extra value one, pushing to (4,4,11,15).
* Each middle copy has to use command zero with implicit distance.
  The tuple stays fixed.
* Only distance code two can encode the last request. It names the
  third entry, so fifteen forces retention and eleven forces a push.

[DelayedChoice](../RCompress/Spec/DelayedChoice.lean) exhausts
legal spellings independently of any tariff. [DelayedInput](../RCompress/Spec/DelayedInput.lean)
proves the source interpretation for every k.
[DelayedBooks](../RCompress/Spec/DelayedBooks.lean) proves both
directions of symbol availability for the actual headers.
[DelayedStream](../RCompress/Spec/DelayedStream.lean) proves
uniqueness, the impossibility of a common first-packet selector
given at most k+1 phrases, and round trips through the byte decoder
for 0 ≤ k ≤ 8,388,599. The upper limit is the one-meta-block cap.
The symbolic schedule family itself allows arbitrary k.

With e extra MLEN nibbles the two packed streams share exactly
106 + 4e low-first bits, then emit false and true respectively.
Their meaningful lengths are 111 + k + 4e and 113 + k + 4e.
The distinction survives byte packing even when the byte counts
coincide. This rules out a universally earlier irrevocable decision
on this information. The claim does not constrain a compressor that
may replace the parse, choose different books or consult the final
distance in advance.

## Measurements and replay

[Rows](Data/Regions.csv) pair the two algorithms separately for
every Canterbury file, minimum match in {3,4} and depth in {1,8,32}.
The 65,536-slot index, WBITS 22 and recent seed with swept books are
common. The frontier minimizes peak frames (including just before
release), total waiting in phrase intervals, row positions and
closure tests. The two solutions tie on compressed size. For a
region of length m, total waiting is m(m−1)/2 because the final
packet can trigger release immediately. The counters ignore
training, time spent resolving each region, output storage and
allocation. Each pair has a real tradeoff in the modeled axes.

| Counter over 66 paired runs | Whole batch | Regions |
| --- | ---: | ---: |
| Largest peak | 124,000 | 154 |
| Total waiting | 66,916,982,503 | 10,058,586 |
| Row positions | 15,225,560 | 5,140,562 |
| Enabled steps | 3,261,773 | 3,261,773 |
| Closure tests | 0 | 1,903,195 |

35 runs had peak at most four. Of 1,467,603 regions, 1,440,714
were singletons. The largest region occurred on kennedy.xls at
minimum four and depth 32. Bytes agreed in all 66 pairs, and both
solvers agreed with the [complete tag oracle](BrotliSchedule.md)
on all 2,940 problems including 520 infeasible ones. Brotli CLI
1.2.0 recovered all 20 delay witnesses and all 11 default file
outputs. Lean also decoded all 11. The fixtures include 65,536
and 65,538 output bytes to cross the first extra-nibble boundary.

Prepare the [corpus](Corpus.md) then run from the repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build RegionStudy DistanceStudy Vectors
v=.lake/build/bin/Vectors
r=.lake/build/bin/RegionStudy
.lake/build/bin/DistanceStudy --oracle
$r --vectors .lake/delay
for f in .lake/delay/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $r "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    $v br-regions < "$f" > .lake/regions.br
    $v br-frozen < "$f" | cmp - .lake/regions.br
    brotli -dc .lake/regions.br | cmp - "$f"
    $v unbr 1100000 < .lake/regions.br | cmp - "$f"
  done
} | cmp - Research/Data/Regions.csv
```
