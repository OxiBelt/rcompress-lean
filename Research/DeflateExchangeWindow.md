# Searching all legal exchanges by a moving partition

For a fixed token path and fixed metadata prices, can one
recover the [optimal transposition](DeflateExchangePrice.md)
without scoring each pair? A global table of independent
single-edit prices fails when one edit changes the run
seen by the other. Preserve that interaction on a small
part of each row of the triangular search space.

## Moving the cut

[XWindowModel](../RCompress/Formats/Deflate/XWindowModel.lean)
processes each alphabet separately. At right endpoint j
with width v, inspect the run immediately to the left
in the **combined** width stream. When this run differs
from v, exclude the whole preceding run from the independent
prefix. Otherwise exclude the matching suffix and one
more position. Clip to the current alphabet. In the latter
case a legal unequal partner in that region can only be
the position just before the matching suffix.

Before the cut the exact two-site price splits into two
directed single-edit prices. Maintain a 16 by 16 grid
indexed by old and proposed widths, with a minimizing
source index and its signed directed cost in each live
cell. The cut never retreats. Insert newly admitted
positions once, then consider one prefix minimum per
positive source width and the coupled fringe. Filter
invalid offers and score the survivors exactly.

## Proof and cost

[ExchangeWindow](../RCompress/Formats/Deflate/ExchangeWindow.lean)
proves the incremental grid invariant and exhibits an
equal or cheaper representative for every legal move.
For valid expansion paths and sendable books,
`Sweep.matches_oracle` equates the two committed
objectives. Retain strict acceptance. A tie may select
different symbols and change the next iteration.

The fringe length plus the next clipped run length is
at most the previous run length plus two. Telescoping
bounds all fringe visits by 2n. One long run can still
cost nearly n at a single endpoint. At most n row
insertions of 16 entries and 15n prefix lookups give
at most 17n candidate scores, capped at 5,406 for
318 widths. This bound counts candidates, excluding
table preparation, row updates and subsequent recoding.
The Lean prototype materializes the candidate list.
A port can fold the minimum while preserving the desired
tie order. Sparse alphabets may favor direct enumeration.

## Experiments

[XWindowStudy](../XWindowStudy.lean) checks ternary
width strings through length seven with and without a
preceding alphabet. The 286-position long-run case
retains all 568 legal pairs. [XSearchStudy](../XSearchStudy.lean)
compares one dense and eleven trained cases, checks
the token body with trailing bits and finds the same
objective on all twelve. The sweep scores 5,079 of
73,902 legal pairs and returns the identical ticket
on nine inputs. Synthetic token bodies exercise the
entropy code without asserting history validity for
every generated copy.

```bash
set -eo pipefail
lake exe XWindowStudy | cmp - Research/Data/XWindow.csv
lake exe XSearchStudy | cmp - Research/Data/XSearch.csv
```
