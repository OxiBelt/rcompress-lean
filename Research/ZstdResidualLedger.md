# Two counters with different horizons

## The source position is a shared limit

A suffix at position i can be preceded by at most i literal
bytes and floor(i/3) matches. These are separate upper
bounds. No assumption that both maxima can occur together
is needed to bound the counters.

[ResidualLedger](../RCompress/Formats/Zstd/Joint/ResidualLedger.lean) uses two [residual transitions](ZstdResidualTransition.md).
A literal advances the first by one. A copy advances the
second by one. Both indices must be updated on either event
because the available horizons change even on the counter
whose value stays fixed. The proof derives the necessary
room from a legal expansion step, using minimum length
three for copies. It then proves index equality and the
exact sum of the two payments.

## Boundary tests

[ZCountersStudy](../ZCountersStudy.lean) checks both source classes, ten input positions, eight
literal counts, seven sequence counts and four token shapes.
The 4,480 control cases compare each deposit with direct fee
subtraction and both indices with full reclassification.
At i=8, nine literal indices times four sequence indices
give at most 36 pairs, before reachability. At i=0 only
one pair remains. Reproduce [ZCounters](Data/ZCounters.csv) with `lake exe ZCountersStudy | cmp - Research/Data/ZCounters.csv`.

These counts describe the header component alone. The
entropy classes, unfinished literal run, committed charge
and direct decoder room still influence search. A dense
product of maximum state counts is unnecessary. Use only
reachable entries and keep the current position once per
row in a future implementation.
