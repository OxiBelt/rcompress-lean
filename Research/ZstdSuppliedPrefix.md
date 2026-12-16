# A sound price for stopping on any row

## Why the terminal price changes away from zero

The existing row solver requires a price for ending on
any row. The [new order](ZstdFeasiblePrices.md) uses the
actual remaining prefix length. Charging a suffix as though
no earlier input existed could require a comparison at an
impossible triple.

[SuppliedPrefix](../RCompress/Formats/Zstd/Joint/SuppliedPrefix.lean) defines the completion that emits the previous i
source bytes as literals. Their count contributes to the
total literal payment and to the first pending literal
length. Sequence count stays unchanged. An induction on
the supplied bytes proves the grouped sequence identity.
The paid counter invariant and the literal payload split
then give the exact final payment. At the actual root
there is no additional prefix and the charge is unchanged.

## Control using actual earlier bytes

[ZCompleteStudy](../ZCompleteStudy.lean) builds reference rows for four sources and two
widths. All 3,583 selected suffixes from 94 rows are
completed using the real prefix. All complete the source
with scalar decoding and price exactly with the real
section writer. Reproduce [ZComplete](Data/ZComplete.csv) with `lake exe ZCompleteStudy | cmp - Research/Data/ZComplete.csv`.

This terminal contract bounds a realizable stored payload
for a suffix. It does not include the decoder work to
emit the prefix. The root issue price still includes
every token in the selected full parse.
