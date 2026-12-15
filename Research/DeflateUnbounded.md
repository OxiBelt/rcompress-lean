# One length alias can change optimal cost without bound

Fix a positive k. Send each literal i from 0 through
13 exactly k × 2^(14−i) times in increasing order.
Follow them by k distance-one copies of length 257
and one distance-one copy of length 258.
[SurplusTokens](../RCompress/Experiments/SurplusTokens.lean)
proves that this sequence expands from empty history
to 33,023k+258 bytes, with exactly one match eligible
for the extra spelling.

## Exact weighted price

[SurplusEvents](../RCompress/Cost/SurplusEvents.lean)
identifies the actual symbol sequence. [SurplusTotal](../RCompress/Cost/SurplusTotal.lean)
shows its ordinary and proxy literal prices are the
[certified histogram objectives](DeflateSlotPenalty.md).
Every distance is one, so each needs at least one
distance code bit and no distance extras. The final
match uses either 285 with no length extras or the
experimental form of 284 with five more bits.
The end marker is included in the histogram.

[SurplusReplay](../RCompress/Formats/Deflate/SurplusReplay.lean)
proves both of the following are attained minima for
the given token sequence and the stated spelling.
The existing trainer attains them too.

| Spelling | Literal and length | Distance and extras | Body total |
|---|---:|---:|---:|
| Ordinary | 65,521k + 30 | 6k + 1 | 65,527k + 31 |
| Alternate | 65,519k + 30 | 6k + 6 | 65,525k + 36 |

[GapWire](../RCompress/Cost/GapWire.lean)
proves selection of the alternate in payload training
exactly from k = 3. The bit advantage there is 2k−5,
unbounded despite just one 258. This does not contradict
the [fixed-book saving limit](DeflateAliasPrices.md).
Requiring an additional code changes the optimal widths
of frequent symbols.

## Complete-file separation

For k ≥ 629 the two-book compatible byte writer saves
at least floor((2k−1,257)/8) bytes against **any**
one final strict complete-tree dynamic block for that
parse. This subtracts the conservative 1,252-bit
[header allowance](DeflateTwoBooks.md). For any desired
gap A choose k = 4A+633. The proof includes a feasible
strict competitor, the compatible file relation and
output expansion. There is no claim against alternate
parses, different block boundaries or a general-purpose
strict compressor.

## Physical checks

`lake exe DGapStudy .lake/dgap` emits both training
choices, even when a strict writer would be preferred.
The [table](Data/DGap.csv) covers k from one through
eight, then twelve and sixteen. The program uses the
reservoir writer up to the last token, emits that token
explicitly at length 258, reads each token with the
compatible parser and checks its exact bit boundary.
Both readers below recovered all twenty wrapped files.

```bash
set -eo pipefail
lake exe DGapStudy .lake/dgap | cmp - Research/Data/DGap.csv
for f in .lake/dgap/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```

For the routine subset append `--quick` after the directory.
Both trained headers are 171 bits in this experiment. Here
the merged case uses the minimum count of 285 positions
instead of the preceding uniform 286-bin comparison.
At k = 3 the one-bit advantage vanishes after rounding.
At k = 16 the difference is 27 payload bits and three
bytes on the wire. The largest actual output is 528,626
bytes. The arbitrary-gap theorem is symbolic.

A practical encoder should revisit the parse before
concluding a new symbol forces this cost. In particular,
the next study can vary the last token without changing
the earlier matched history. Such moves are excluded
by the fixed-token lower bound.
