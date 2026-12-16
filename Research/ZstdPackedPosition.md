# A reversible five-byte coding state

## A complete identity proof

Start with any valid suffix expansion in a block of at most
131,072 bytes. The [shape theorem](ZstdLayoutFacts.md)
makes the state eligible for the regional rank. Its [total
bound](ZstdLayoutCatalog.md) at every positive width through
134 ensures conversion to a 40-bit word is exact. Locate
the containing region, invert its local rank, then rebuild
the omitted fields.

[PackedPosition](../RCompress/Formats/Zstd/Joint/PackedPosition.lean) proves both [scalar](ZstdDenseRead.md) and [parallel](ZstdParallelAddress.md)
recovery. At width 128 six binary steps or lane counts [5,6]
suffice. Width 133 admits [5,5]. With the same layout and
row position, comparing the packed words gives precisely
state equality. The proof permits either literal meter.
There is no need to decode keys on the equality path.

## Scope

[ZSmallKeyStudy](../ZSmallKeyStudy.lean) exercises 24,582 relaxed shape controls per layout.
Every width tested uses the 40th bit. All 98,328 controls
return identical states from both lookups and the integer
address agrees before and after conversion. Reproduce [ZSmallKey](Data/ZSmallKey.csv)
with `lake exe ZSmallKeyStudy | cmp - Research/Data/ZSmallKey.csv`.

The result excludes shared position, prices, decoder room
and witnesses from the five-byte field. It does not show
that every 40-bit input is valid or that five bytes is
minimal among arbitrary representations. An internal table
can trust a key produced by this encoder under the proved
invariants. A boundary accepting arbitrary bytes would
need extra validation.
