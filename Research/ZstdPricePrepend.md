# Close one delayed length and open another

## The copy transition

Before prepending a copy, its successor's pending count
is resolved at zero additional literals. The copy itself
becomes the new pending state, with its own earlier literal
count p. In the old header context the new copy contributes
one to the future match count. The [deposit law](ZstdPriceShift.md)
accounts for this step without duplicating either header.

[PricePrepend](../RCompress/Formats/Zstd/Joint/PricePrepend.lean) derives an equivalent label update with no additional
literal-pool charge. If the successor already contains a
copy, monotonicity follows by removing an equal raw-literal
term from the earlier predefined-table transition. If the
successor is raw, the new sequence initializes the entropy
stream. Its two possible competitors have the identical
initial class. Only the extra fields need charging here.

## Tests

[ZCarryStudy](../ZCarryStudy.lean) checks 11,520 state and price updates in synthetic
header contexts. It includes a raw tail, a trailing literal,
one copy and a mixed suffix. These are local algebra tests,
not statements that the suffix can run without preceding
history. Reproduce [ZCarry](Data/ZCarry.csv) with `lake exe ZCarryStudy | cmp - Research/Data/ZCarry.csv`. The live search will
supply the valid-class and representable-sequence hypotheses
using graph paths.
