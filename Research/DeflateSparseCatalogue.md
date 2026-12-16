# Place fifteen equal-width literals and one end marker

[SparseCatalogue](../RCompress/Formats/Deflate/Coupled/SparseCatalogue.lean) places a live interval at one of 0, 103, 118, 133 or
138, with an isolated live end marker at 256. Sixteen width-four
leaves fill the tree. The zero distance width declares that no
distance will be used.

Three direct fours followed by two six-entry repeats produce
15 live positions. Split 241 zero positions between two long
commands on either side, or use 103 then 138 after a leading
interval. The last two commands emit four and zero. Prices for
16, 18, 0 and 4 are 2, 3, 3 and 1. Twelve metadata fields and
35 command bits give 85 bits before the three framing bits.

The last two intervals overlap by ten. [KCBandStudy](../KCBandStudy.lean) checks all
candidate positions and records each actual support in [KCBand](Data/KCBand.csv).
Use this layout when header cost and decode regularity justify
admitting unused symbols. Reproduce with `lake exe KCBandStudy | cmp - Research/Data/KCBand.csv`.
