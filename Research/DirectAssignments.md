# Eliminating two dimensions of the joint oracle

## The first refinement

Fix any domain on which every accepted token sequence decodes
the same bytes. To represent a sequence and coding derivation,
check the mandatory history, attach its [canonical suffix
profile](DirectReverseTokens.md) and retain its code state
and witnesses. Prune under the [continuation order](DirectLabels.md).
Only after that step apply the terminal price function and
prune by the two observable prices.

The central theorem `recover` in [DirectAssignments](../RCompress/Algorithms/Waves/DirectAssignments.lean) accepts **any** covering
antichain under this contract, which allows a later parser to
avoid explicit enumeration. Given a competitor, its program
certifies sufficient history. The maximal program and direct
schedule have no greater issue count. An intermediate survivor
has compatible coding state and weakly lower charge and issue
profile. Applying the identical closing charge and then the
projection filter gives global coverage. Conversely every
returned record has an actual admitted coding path and a
recoverable certified schedule. This proves exactness against
the [independent objective](DirectObjective.md).

## Evidence and remaining work

[PProjectStudy](../PProjectStudy.lean) uses a three-state synthetic tariff with copy alternatives,
a four-byte preset and eight short byte strings. The 240
input, width and history combinations give 70,316 joint product
entries. Replacing the operand and task choices leaves 1,840
admitted coding witnesses. Context pruning gives 635 rows
before terminal projection and 312 efficient solutions after
it. All 312 replay the expected bytes at the reported cost.
Reproduce [PProject](Data/PProject.csv) with `lake exe PProjectStudy | cmp - Research/Data/PProject.csv`.

This intermediate executable can still be exponential in both
paths and encodings. It is useful for differential testing at
sizes beyond the full product oracle. Retain the cheaper
separator only with the stated state and price obligations.
