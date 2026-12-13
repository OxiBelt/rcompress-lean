# Six binary answers for eight Brotli ticket choices

The [four-cost run solver](BrotliBursts.md) used separate distance
menus for every entering history. At default parameters, even an
otherwise simple isolated run could pay for 23 distance candidates
up front. This experiment factors the menus, proves the exact search
result and finds a tight binary decision bound.

## Four or five prices

Hold the current distance h fixed throughout the run. Write the
base recent tuple as (h,b,c,d). A nonzero alias for h can use the
second, third or fourth position or a small change to the second.
A change to the first cannot give the same positive distance.
There is also one ordinary numeric spelling.

For all eight [slot views](BrotliRecent.md), the second position
is h or b. For h its only contribution is selector 1. For b it
either supplies that same selector, a single selector in 10–15
or none. The other possible selectors are 2 and 3. Slot zero
makes all three exact selectors usable. Slot seven includes the
original b. The numeric spelling is the same in every slot.

[TicketSet](../RCompress/Cost/TicketSet.lean) proves equality of
the symbol union, absence of duplicates and cardinality four or
five under the normal numeric-tag bound. The bound follows from
the existing inverse theorem for positive within-window distances.
An upper bound on the number of distinct prices refers to symbol
queries, including queries that find an absent price. Several
symbols can have equal price in the model.

## A six-comparison circuit

Let A and B be the respective second-position choices, C and D
the tickets for codes 2 and 3, and E the numeric ticket. Prices
include distance extra bits. Unavailable is ordered after every
integer. Within each row, ties prefer the second-position
selector, then C, D, E in that order. For X equal to A or B,
compute the winning *ticket* for each subset

    X E        X C E        X D E        X C D E.

The actual slot picks one subset by equality tests on its third
and fourth recent entries. These history comparisons are separate
from the six price comparisons.

1. Compare C and D, letting L be the lower and H the higher.
   C wins a tie. Compare H with E, preferring H on equality.
2. If H wins, both beat E. For each X compare X with H.
   If X wins, X already wins the base and high-only cases.
   Compare X with L for the remaining two cases. If H wins,
   L wins both cases containing it and H wins the high-only
   case. Compare X with E for the base case.
3. If E beats H, H never wins. For each X compare X with E.
   If X wins, compare X with L. Otherwise compare L with E.
   Use the first result in the two cases without L and the
   second in the two cases with L. Map low and high back to C
   and D according to the first comparison.

The [ordered-pair proof](../RCompress/Algorithms/TicketPairs.lean)
and [six-bit transcript](../RCompress/Algorithms/TicketGrid.lean)
handle missing prices and ties directly. [TicketMemo](../RCompress/Algorithms/TicketMemo.lean)
equates the shared lookup with eight separate searches as functions.
[TicketEngine](../RCompress/Algorithms/TicketEngine.lean) substitutes
it into the backward pass and proves equality of complete answers
for any cutoff. The numerical prices, selected indices, paid
extra values and packet order all survive. This equality compares
the two run solvers. The earlier comparison with the ordinary
per-phrase solver guarantees the minimum amount.

## Why five binary answers cannot suffice

Fix the base tuple (4,5,4,11) and ordinary parameters (0,0). Both
choices of X need all four subsets. The distinct distance codes
are 1, 10, 2, 3 and 17. Code 17 has one extra bit and value one
for this request. A trial assigns the five *total* prices 2 to 6
in a permutation. The numeric prefix width subtracts one. Complete
the code space with width-six leaves, including selector zero and
numeric code 18 to reach these states.

[SixQuestions](../RCompress/Experiments/SixQuestions.lean)
supplies 44 concrete assignments with pairwise distinct eight-code
answers. For each one it proves completeness in the Kraft model
and existence of a serialized prefix whose active word lengths are
exactly the posted prices. [TicketDepth](../RCompress/Cost/TicketDepth.lean)
proves any tree that asks binary questions about the prices and
returns a **fixed code vector at a leaf** needs depth at least six.
A tree of depth five has only 32 leaves. The proof allows arbitrary
binary predicates, and gives a depth-six tree on these assignments.
The executable circuit computes the six
bits once. The illustrative abstract tree can reevaluate a bit's
dependencies. The argument does not bound target instructions,
multiway table lookups, parallel rounds or a solver queried for
only one of the eight outputs.

This pattern can occur in a real stream. Insert four A bytes and
execute eight copies of length two with distances 4, 5, 5, 5, 4,
4, 4, 4. Holding or pushing on equal requests can produce each of
the eight distinct tuples. [TicketArrival](../RCompress/Experiments/TicketArrival.lean)
constructs the paths. Append a ninth copy from distance four,
using the winning nonzero index for the reached slot. With a
singleton literal tree and simple command pair 128 and 160,
[TicketWire](../RCompress/Experiments/TicketWire.lean) proves
decoding to 22 A bytes for every row and every slot. This is a
ticket-choice problem with a push required. These examples need
not force a push in an unrestricted packet optimizer.

## Query threshold and evidence

Replacing the setup count in the [candidate-query model](BrotliBursts.md)
saves at least 19 queries per factored run. The first three frames
visit slot 7 three times, slot 3 at least twice and slot 1 at least
once. These visits alone cover a surplus of six queries over the
shared table and action menus. Each later repeat contributes at least
twelve. [TicketWork](../RCompress/Cost/TicketWork.lean) proves

    n ≥ 3  implies  ordinary ≥ shared + 6 + 12(n − 3).

At default parameters the length-70 example attains equality
throughout this range. Two copies cost eight queries with sharing
and seven ordinarily. Thus the change moves the sharp threshold
from five to three.

[TicketStudy](../TicketStudy.lean) independently searched all
120 strict rankings. There were 44 answers. Of the ten possible
first pair tests, only (2,3), (1,17) and (10,17) could complete
within six tests. See the [branch counts](Data/TicketSearch.csv).
Another experiment scanned all numeric bands using the forward
resolver and listed short selectors in tie order. It checked 884,736
slot prices across all 64 configurations, including 122,325 missing
results. All agreed. All 352 serialized examples passed Lean
decoding, cap rejection at 21 bytes and Brotli CLI 1.2.0 decoding.

[Per-parse rows](Data/Tickets.csv) retain the same objectives
and 66 Canterbury parses as [Bursts.csv](Data/Bursts.csv). The
executable solvers at thresholds one and three agreed on every
packet and price. Other limits are projections. As before, zero
in the CSV indicates the ordinary control. At limit three, setup
queries fell from 585,572 to 88,221. An additional six binary
comparisons per factored run give 132,294 such comparisons at
that limit. These replace the separate ticket minima and are
outside the candidate count. 861 of 924 rows survive the
three-axis frontier with ties retained.

| Limit | Total queries | Matrix and exit edges | Restoration cap | Fewer / more queries than control |
| --- | ---: | ---: | ---: | ---: |
| Control | 8,948,604 | 0 | 0 | 0 / 0 |
| 1 | 3,440,721 | 3,148,532 | 580,368 | 18 / 48 |
| 2 | 3,433,878 | 2,813,900 | 540,386 | 30 / 0 |
| 3 | 3,493,283 | 2,653,628 | 516,274 | 24 / 0 |
| 5 | 3,707,780 | 2,423,816 | 475,869 | 21 / 0 |

The two-copy threshold saved queries here but has a proven loss
elsewhere. The three-copy setting used fewer matrix edges.
Target-specific costs of selection, ticket access, buffering and
restoration remain open. A future implementation should retain
the original lookup for differential checks, including empty and
singleton alphabets and equal-price cases.

## Replay

Prepare the [corpus](Corpus.md) first. The paired file check uses
the same cutoff for both ticket implementations.

```bash
set -euo pipefail
export LC_ALL=C
lake build TicketStudy BurstStudy Vectors
v=.lake/build/bin/Vectors
t=.lake/build/bin/TicketStudy
$t --oracle
$t --search | cmp - Research/Data/TicketSearch.csv
$t --vectors .lake/tickets
for f in .lake/tickets/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    .lake/build/bin/BurstStudy --shared "$f" > .lake/part.csv
    if [ "$first" = yes ]; then head -1 .lake/part.csv; first=no; fi
    tail -n+2 .lake/part.csv
    $v br-tickets 3 < "$f" > .lake/tickets.br
    $v br-bursts 3 < "$f" | cmp - .lake/tickets.br
    brotli -dc .lake/tickets.br | cmp - "$f"
    $v unbr 1100000 < .lake/tickets.br | cmp - "$f"
  done
} | cmp - Research/Data/Tickets.csv
```

All 11 selected file streams passed both decoders.
