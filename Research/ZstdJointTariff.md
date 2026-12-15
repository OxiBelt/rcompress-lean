# A token-native exact bit tariff

## No pending physical match in the state key

The [deferred fold](ZstdJointLiterals.md) charges extra
fields and update widths to transitions. Add eight per
literal immediately. At the beginning of the path,
resolve the outstanding literal count and add the initial
state fields only for nonempty sequence lists. The
committed cost is stored separately from the state, so
otherwise equivalent continuations with different past
charges remain comparable.

[BitTariff](../RCompress/Formats/Zstd/Joint/BitTariff.lean) gives a deterministic specialization of the
[generic tariff](DirectLabels.md) and proves uniqueness,
a closed price theorem and the bit and issue projection.
`representation` identifies the code record's deferred
state and committed charge. `priced` recovers the independent
[exact variable score](ZstdExact.md). The transducer emits
unit tags since this model uses explicit distances only.

## Limits

A cheaper bit score can fail to minimize bytes after literal
compression, count headers and padding. Further, changing
the offset spelling can alter future repeat availability.
Neither opportunity is credited to this scalar model.
The later physical query must compare its own objective.
Consuming and producing actual physical symbols remains a
separate correctness obligation from the arithmetic charge.

[ZBitStudy](../ZBitStudy.lean) enumerates 1,917 valid parses on nine block-local
sources. All preserve the source, have exactly one transducer
price and agree on that price. 1,908 contain a match. The
number of distinct terminal keys peaks at 30 for the tested
sources. Reproduce [ZBit](Data/ZBit.csv) with `lake exe ZBitStudy | cmp - Research/Data/ZBit.csv`.
