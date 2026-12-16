# Close twelve sparse parser variants against the baseline

[LearnedSweep](../RCompress/Formats/Deflate/Learned/LearnedSweep.lean) starts with N+1 units of fuel and the short empty ring.
It composes the [row accounting proof](DeflateLearnedWalk.md)
with additive closure, the full masked solver and ordered support
filtering. The result preserves the same token sequences, states,
prices and ties. For arbitrary depth it covers the candidate graph.
For full depth it covers the complete supported domain with the
specified history allowance. The tariff still belongs to one book.

[JOrbitStudy](../JOrbitStudy.lean) crosses seven models, three source families and twelve
source lengths. Every request uses a preset and the same graph
across three table layouts and four jump choices. It checks list
equality and decodes the retained blocks. The binary counters are
recorded once per request to avoid multiplying them by the number
of equivalent layouts. Reproduce [JOrbit](Data/JOrbit.csv) with `lake exe JOrbitStudy | cmp - Research/Data/JOrbit.csv`.

For a future port, construct the support mask once for each book
and cap, build the selected price table, then choose a jump policy
and reuse its interval table until the support mask changes.
Maintain one absolute insertion counter. Guard the terminal row,
mask stale reads and stop at full-gap exhaustion. Include table
construction, mixed-width reads, labels, history and witness
lifetimes when testing memory usage. A dense book can make the
skip logic entirely redundant.
