# Combine two charge-preserving reductions

## Normalize after every transition

Compose [third-entry settlement](ZstdPriceQuotient.md)
with [terminal extraction](ZstdPriceTerminal.md). The
last surviving record can pay five bits now whenever
the target is outside the update exception interval.
Both transformations require an additional scalar
payment, which is part of the equality invariant.
[PriceNormal](../RCompress/Formats/Zstd/Reverse/PriceNormal.lean) proves applying the combined reduction again
changes nothing and costs zero.

## Why the distance alphabet matters

[INormStudy](../INormStudy.lean) compares different target sets. Eight ordinary
distances yield 1,585 residuals, eight exceptional
distances give 3,169, and an equal mix gives 2,377.
All three have 11,233 unreduced patterns. In the first
set the maximum immediate payment is eleven bits. A
shifted third command can settle at six while the
new last record extracts another five. Reproduce
[INorm](Data/INorm.csv) with `lake exe INormStudy | cmp - Research/Data/INorm.csv`.

The optimization concerns distinguishing future prices.
It does not reproduce the original pending list, its
literal flags or actual sequence tags. Keep tokens or
another independent emission witness.
