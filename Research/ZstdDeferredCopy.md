# Settle or extend one offset on a reverse copy

## Reverse one distance

When the new distance is already in the recorded
prior history, [absorption](ZstdDeferredPrior.md)
allows the entry to remain unchanged. When two distinct
prior distances are known and this distance is new,
the incoming triple is now fully known and the charge
can be settled.

With fewer than two recorded distances, a new
occurrence of the target itself also fixes its rank.
At rank one the prediction uses value one. At rank
two it uses value two with literals or one without.
All other cases extend the recorded prior list.

[DeferredCopy](../RCompress/Formats/Zstd/Reverse/DeferredCopy.lean) proves the resulting fee identity for every
incoming anchor and inherited literal count. This
is a reverse evaluation of a deterministic prediction.
It does not directly validate a speculative sequence
of offset values for transmission.

## A finite differential check

[UAbsorbStudy](../UAbsorbStudy.lean) examines 1,080 combinations of pending state,
request and older distance. Each update is checked
against forward evaluation under 125 entering histories
and two inherited counts. Reproduce [UAbsorb](Data/UAbsorb.csv) with `lake exe UAbsorbStudy | cmp - Research/Data/UAbsorb.csv`.
Each entry uses bounded comparisons. A bound on the
number of entries is needed before drawing a conclusion
about total work per copy.
