# Deferred emission and deterministic ties

[ProposedOrder](../RCompress/Formats/Brotli/Snapshots/Order/ProposedOrder.lean) stores one natural unit, a permutation list and the ordinal byte charge. The permutation maps encoded positions to original labels. For unit zero it is the identity. At a better offer, replace the incumbent and release the old order. The comparison needs neither the serialized fields nor the cost of a separate copy of the same book.

The representation still has to hold the original ranks, a current candidate and the solver workspace. Retaining one proposal only bounds the state between iterations. The final winner must be assembled and its own cost included before handing it to the cache. The current model does not charge allocation granularity.

[MQOrderStudy](../Experiments/MQOrderStudy.lean) tracks replacements and ties while separately constructing each candidate for validation. [MQOrder](Data/MQOrder.csv) records the size of the final order and the winning period. Reproduce with `lake exe ScreenOffersStudy MQOrder | cmp - Research/Data/MQOrder.csv`.
