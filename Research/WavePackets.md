# Pricing token packets without an expanded list

## Production of operations

[WavePackets](../RCompress/Algorithms/Waves/WavePackets.lean) replaces the list of n identical backward-distance operations
by a decreasing counter. A token is checked against the current
output credit, legal length range, window and available history
before the processor calls the supplied operation fold. History
availability saturates at the window, even when an external
dictionary is longer. No actual byte is needed to compute the
prices for this fixed token stream.

`exact` proves equivalence for arbitrary downstream folds.
`regroup` proves token packet invariance. The specialized estimator
uses the [relative boundary state](WaveBoundaryEngine.md), the
[residue window](WavePriceCells.md) and the
[fee-ordered optimization](WaveModeScan.md). `answer` identifies
the returned price with the independent exhaustive oracle on the
same program. The outer option records source validity. The inner
option records feasibility under the menu. An empty input can
have a price of zero even for an empty menu.

## Work, limitations and evidence

The admission count is at most the lesser of token count and
credit plus one. There are at most credit operation calls, even
on rejection. The cost of each operation includes updating
jump levels, the mode row and its price queries. The executable
keeps the output credit and growing exact price separately from
the bounded historical cells. It computes the price of a known
parse and cannot recover its earlier wave choices from this
state. Receiver-side validation of compressed bytes remains a
separate requirement.

[WTokenStudy](../WTokenStudy.lean) checks nine token families at all two-part cuts with
extra empty packets. It includes a preset larger than the
window, a late missing history byte, an out-of-window copy,
a zero length and a 2^80 length. Of 108 configurations, 40
are admitted and 26 are schedulable. The direct comparison
checks all 576 cuts. Reproduce [WToken](Data/WToken.csv) with `lake exe WTokenStudy | cmp - Research/Data/WToken.csv`.

Carry the branch parameters and checked state across packets.
Use a stream of increments when even the absolute accumulated
price must stay outside the planner. Keep side effects separate
from a speculative quote. A rejected suffix invalidates the
whole answer.
