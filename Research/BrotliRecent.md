# Eight recent histories and 24 reachable subsets

For a fixed sequence of [local phrases](BrotliPhrases.md), choose
how each distance is spelled. [RFC 7932 §4](https://www.rfc-editor.org/rfc/rfc7932.html#section-4)
allows a recent code, an explicit number and in some cases an
implicit last distance. The next state depends on the spelling.
The analysis here excludes transformed dictionary references,
whose update rules differ. It does not restrict how an LZ parser
produced the fixed local distances.

## Four registers, three decisions

For any real copy of distance d, code zero leaves the state
unchanged. Every other code pushes d. When d differs from the
latest entry only the latter is possible. When d equals it,
both can be realized using explicit tags regardless of whether
the command permits hiding the distance. Therefore the latest
entry after a copy is d in every branch.

Maintain a common four-tuple A,B,C,D. Start from the actual recent
tuple. Suppress a push to the common tuple if the next distance
equals A. Otherwise set it to d,A,B,C. Each possible actual
history is determined by three flags. Read them most significant
first, beginning at A. A zero repeats the last entry and a one
advances to the next entry of the common tuple.

| Slot | Actual recent values |
|---:|---|
| 0 | A A A A |
| 1 | A A A B |
| 2 | A A B B |
| 3 | A A B C |
| 4 | A B B B |
| 5 | A B B C |
| 6 | A B C C |
| 7 | A B C D |

Start in slot 7. Code zero leaves the slot alone. For a nonzero
code replace slot i by floor(i/2) plus four if d differs from A,
or floor(i/2) otherwise. [RecentSlots](../RCompress/Algorithms/RecentSlots.lean)
proves that this representation preserves the exact history.
If neighboring entries in the initial tuple happen to coincide,
two slots can denote equal histories. Counting slots remains an
upper bound. [RecentReach](../RCompress/Spec/RecentReach.lean)
gives a converse using a separate branching enumeration.

## Exact live subset

Track a triple of additional same-distance pushes available in the
newest, preceding and third runs. Saturate these counts at three,
two and one respectively. On an equal distance increment the first
with saturation. On a change shift them one place, applying the
new saturation limits, and start the newest at zero. The tuple
(a,b,c) has index 6a+2b+c. Its initial value is zero.

A slot is enabled exactly when its runs of zero flags fit in
those counts. For example, slot 2 requires both a and b positive.
Slot 6 requires c positive. Slot 7 is always available.
[SlotProfile](../RCompress/Algorithms/SlotProfile.lean) verifies
the transitions. [LiveHistories](../RCompress/Spec/LiveHistories.lean)
proves that the enabled views give precisely all histories of
legal packet schedules. [SlotTable](../RCompress/Algorithms/SlotTable.lean)
refines this calculation to a 24-row lookup with two next indices
and a total of 108 live slot references. A packed implementation
can store each transition in five bits and the enabled set in one
octet. Retaining the common tuple is necessary for value queries.

All 24 subsets are reachable and distinguishable by membership.
[HistoryPeak](../RCompress/Cost/HistoryPeak.lean) constructs
representatives using an eight-byte prior history and proves that
at least eight phrases are required to enable all eight slots.
A useful level function adds a+b+c, with two more when c is
positive and otherwise one more when b is positive. A transition
can increase it by at most one. Full occupancy requires level eight.

[RecentSharp](../RCompress/Experiments/RecentSharp.lean)
starts at the ordinary initial state with no byte history. Insert
four copies of byte 0x41 and follow with copies of length two at
distances 4,6,6,6,8,8,8,8. All eight final histories occur for
this one 20-byte output. They have distinct positive four-tuples.
[CacheMinimal](../RCompress/Cost/CacheMinimal.lean) proves that a
single explicit tag in 0 through 3 can distinguish any pair by
the distance it names. An exact summary answering these continuation
legality queries needs at least eight values. This lower bound
does not require eight live states on every parse, nor does it
exclude smaller summaries when a downstream observation is weaker.

## Generate all necessary spellings

For the first two registers, look at the signed difference from
the target. Zero selects that register. Magnitudes one to three
select one of the three signed pairs. Larger magnitudes contribute
no selector. Test registers three and four for equality. There
are at most four recent selectors. [AliasBand](../RCompress/Algorithms/AliasBand.lean)
proves exact equality with checking all sixteen short codes by
their decoded distance. Positive targets matter because saturating
subtraction can produce duplicate invalid zeros.

Add the unique numerical representation. Also add a hidden tag-zero
choice if permitted by both band indices and the latest distance.
[CopyMenu](../RCompress/Algorithms/CopyMenu.lean) proves coverage of
every spelling and a sharp maximum of six when all four registers
equal the target. This is a local menu bound. It does not say that
all six choices lead to different future states.

An insertion reaching MLEN still emits a command including copy
length extras. That copy will be ignored. Any valid length can be
replaced by its band base without changing the tag, charged extra
width, emitted literals or state. [TailMenu](../RCompress/Algorithms/TailMenu.lean)
therefore tries the 24 explicit bands and at most 16 implicit bands.
The latter are possible for insert lengths through nine. The 40
bound is attained, for example, at a one-byte final insertion.
[CacheWork](../RCompress/Cost/CacheWork.lean) bounds state visits by
eight times the phrase count. For V visits the sum of the menu
sizes is at most 6V+272, allowing up to eight terminal menus in
place of real copy menus.

## Executable policy and results

[RecentPolicy](../RCompress/Algorithms/RecentPolicy.lean)
first takes an implicit match if legal, then checks the first
register including its signed alternatives, the second register
with signed alternatives, the third and fourth, and finally the
numeric code. It keeps terminal copy length two. The proof
identifies this implementation with the first member of each
menu and constructs a complete schedule. Retrain the books after
scheduling. This is a local baseline. The history and prices can
make later decisions more important than the immediate saving.

[CacheStudy](../CacheStudy.lean) checks all 4,096 tuples with entries
1 through 8 against targets 1 through 12. The counts for zero,
one, two, three and four recent matches are respectively 14,076,
14,992, 16,104, 3,728 and 252. All 49,152 matched enumeration.
Every sequence of equal/change decisions through ten copies was
checked against unmerged histories, giving 2,047 patterns and
88,573 raw paths. The scan visited all 24 profiles.

[Per-input results](Data/HistorySlots.csv) reuse the [indexed
writer](BrotliPhrases.md) with WBITS 22, 65,536 slots and both
distance control fields zero. Each comparison keeps the parse
fixed, with independently depth-swept books for each spelling.
At minimum match four and depth eight there were 286,921 copies.
The heuristic emitted 59,363 implicit, 18,697 explicit recent
and 208,861 numeric distances. It decreased total bytes from
787,563 to 691,366. Of those savings, 94,943 bytes came from
kennedy.xls alone. Four of the eleven files grew. For the same
population, the exact slot scan finds 536,084 visits against
2,295,400 at eight per phrase. The complete menus contain 1,535,049
alternatives. This is prospective scheduling work, separate from
the first-choice encoder.

Across 66 fixed parses, 37 shrank and 29 grew. Only four reached
eight slots at any point. On plrabn12 at minimum match three
and depth one the heuristic added 180 bytes. Even though extras
fell from 1,036,966 to 1,032,209 bits, command and distance words
grew by 6,149 bits and their headers by another 47 bits. Keep
these components separate when assessing a new scheduling rule.

## Replay

```bash
set -euo pipefail
export LC_ALL=C
lake build Vectors CacheStudy
exe=.lake/build/bin/CacheStudy
v=.lake/build/bin/Vectors
$exe --oracle
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/cache-part.csv
    if [ "$first" = yes ]; then head -1 .lake/cache-part.csv; first=no; fi
    tail -n+2 .lake/cache-part.csv
    $v br-recent < "$f" > .lake/recent.br
    brotli -dc .lake/recent.br | cmp - "$f"
    $v unbr 1100000 < .lake/recent.br | cmp - "$f"
  done
} | cmp - Research/Data/HistorySlots.csv
```

Prepare the [corpus files](Corpus.md) first. Both decoders
recovered all 11 sources. The external decoder was Brotli CLI
1.2.0. No performance measurement of a production implementation
was made.
