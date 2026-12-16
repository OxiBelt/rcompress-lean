# Transfer explicit-offset filtering

## A header-neutral substitution

The earlier [offset comparison](ZstdJointOffsets.md) orders
equal-length explicit copies by the offset field width and
checks the direct continuation for every room state.
The [residual solver](ZstdResidualSolver.md) adds two counter
updates. Their horizons depend on the source position and
token length. Their increments depend on the token kind.
Both therefore remain identical under that substitution.

[ResidualFilter](../RCompress/Formats/Zstd/Joint/ResidualFilter.lean) transfers the edge replacement theorem to this machine.
The coverage argument allows different witnesses. For complete
graphs the pruned solver still has exact oracle price sets.
For bounded graphs the filter preserves the original modeled
search over admitted edges. The earlier proof needs the
minimum match length to exclude equal-size literal and copy
ambiguity.

## Test the filter separately

[ZOffersStudy](../ZOffersStudy.lean) fixes graph parameters within each paired request and
compares both scaled and stored prices. In 16 trials, 1,716
candidate edges compress to 1,193. The 24 final witnesses
replay with matching wire sizes and happen to be unchanged
on this grid. Reproduce [ZOffers](Data/ZOffers.csv) with `lake exe ZOffersStudy | cmp - Research/Data/ZOffers.csv`.

Count edge generation and span filtering separately in a
future system. A smaller edge set can still require more
work on shallow chains. Repeat offsets, an adaptive table
or a distance-dependent header payment require new transfer
proofs.
