# Six queries are necessary for a realizable width-eight response

[Six measurements](DeflateSixQueries.md) recover the full price
function of any positive width in a DEFLATE book satisfying the
transmitted counts. Can an adaptive process use only five on
actual legal codebooks? The answer is no for width eight.
A query may choose **any** pair of widths in 0 through 7, with
zero meaning disabled. The candidate book is hidden. The
observer sees only responses and its own previous questions.
It is important to keep that restriction when applying the result.

## A finite obstruction to every short adaptive policy

[DSharpModel](../RCompress/Formats/Deflate/DSharpModel.lean)
constructs a center and 21 different neighboring seven-counter
responses. Each has an explicit width sequence, 261 literal
lengths, distance lengths [0], an exactly filled literal tree
at depth 15 and an encodable header whose decoder preserves
arbitrary trailing bits. The width-eight runs actually realize
the advertised response. The witnesses use literals, so no
distance symbol is required.

[TariffMinimum](../RCompress/Formats/Deflate/TariffMinimum.lean)
maps a query to the indices of neighbors that agree with the
center. Only 13 different masks remain after deduplicating the
64 numerical queries. The kernel checks a finite certificate
that all choices of at most five masks have nonempty
intersection. `survives` proves why the include-or-skip
certificate also covers repeated masks and arbitrary order.

For any deterministic adaptive strategy follow the transcript
on the center. Some neighbor agrees on all of these questions.
By induction the strategy follows exactly the same trajectory
on that neighbor. Their full functions differ. The upper
strategy from the earlier six measurements therefore attains the
minimum. The lower bound applies to numerical measurement.
An encoder that can directly count runs has more information.

## Replay and handoff

[DMinStudy](../DMinStudy.lean) independently folds the masks
and compares each intersection with direct membership testing.
All 1,287 choices of five distinct masks leave a survivor.
At six, 90 of 1,716 choices isolate the center. Isolating a
single center alone does not establish the global upper bound.
[DSharpStudy](../DSharpStudy.lean) emits 22 complete gzip members
and checks both exact-output success and a one-byte-short
allowance. Reproduce [the masks](Data/DMin.csv) and
[the wire table](Data/DSharp.csv) with the following commands.

```bash
set -eo pipefail
lake exe DMinStudy | cmp - Research/Data/DMin.csv
lake exe DSharpStudy .lake/dsharp | cmp - Research/Data/DSharp.csv
for f in .lake/dsharp/*.gz; do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
  pigz -dc < "$f" | cmp - "${f%.gz}.bin"
done
```

For a table-based implementation with this interface, allocate
six queries in the worst case. A full state encoding may trade
probe cost for storage and projection arithmetic. Retain the
center and its neighbors as negative tests for schemes that
drop a query or accept early based only on a partial response.
