# Score a cut before constructing the file

[PlacementPrices](../RCompress/Formats/Container/PlacementPrices.lean)
combines three prior results. A [shared position view](ContainerPlacementCursor.md)
provides the local neighbors and the maximum remaining pointer.
[Address and extent checks](ContainerPlacementLimits.md) eliminate
unwritable directories. The [placement formula](ContainerPlacementCosts.md)
computes all three costs directly from that view.

## Equivalence including failure

Build one basis from the original pieces. It records the original
byte extent, original directory writability and event validity
with a positive resource count. At a cut, the candidate must also
have a representable directory position, valid neighbor relations,
a valid shifted maximum and a span inside the total limit. For
a passing cut the stored result gives the suffix query index,
insertion offset, span, both header weights and all three costs.

The independent `observe` path runs the single-position choice
and constructs the file, its prefix through the directory and
the exact comparison queue trajectory. It is intentionally
expensive. `complete` proves equality including refusal under
the original [source contract](ContainerDirectoryWriter.md).
No meaningful estimate is required when the unshifted directory
is invalid. `query` then specializes the result to every
available size in the calendar vector. `delivers` connects a
successful observation to the complete-file inspector.

The costs and allowed positions are invariant across the two
footer-bit conventions and both padding policies for this
writer. The flags differ, and the footer is always physically
last. There is no claim that the general readers for these
profiles accept identical files.

## Execution and evidence

[OPriceStudy](../OPriceStudy.lean) checks 282 placements from
18 inputs, with all four profiles at each cut. All 1,128
comparisons agree, including rejection and the specific query
index. Among accepted positions, three transitions toward the
beginning reduced the complete file length despite monotone
directory size. No availability ties occurred on this grid.
[A separate fixture](ContainerPlacementCascade.md) exhibits
both a tie and a reversal. Replay [the results](Data/OPrice.csv)
with `lake exe OPriceStudy | cmp - Research/Data/OPrice.csv`.

After the basis and scans, each evaluation uses a fixed number
of field tests and arithmetic operations plus one pointer-width
calculation. The guard bounds an admitted position to at most
nine groups. Cost excludes output materialization and any
resource processing. Preserve the query index even when two
placements have equal costs, so the chosen split is reproducible.
