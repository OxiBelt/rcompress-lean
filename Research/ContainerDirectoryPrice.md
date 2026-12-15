# Directory spans as moving address events

[RFC 9841 §8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10)
places absolute addresses inside the central
directory. Inserting a directory of extent x
leaves its earlier rows unchanged and adds x to
positions on the later side. The repeat pointer
moves when the first repeated metadata follows
the insertion. Copied header contents stay fixed.

## Reduction

[DirectoryPrice](../RCompress/Formats/Container/DirectoryPrice.lean) separates the tag, fixed row charges and
one byte for each moving field. For an unshifted
address a, each further byte appears when a+x
reaches a power of 128. The corresponding event
is at max(0,128^j−a) for j from one through
eight. The width identity assumes the shifted
address fits the 63-bit bound. A threshold of
zero charges a byte already present at the base.

The inner size is the static charge plus the
number of active events. The outer varint prices
that result using the [monotone sweep](ContainerSizeSweep.md).
`exact_span` proves the serialized length at the
selected span assuming the shifted directory is
valid. `no_smaller` compares with any valid
proposal whose ordinary serialization fits
inside its offered space. A separate construction
must still establish writability and handle the
possibility of other wire spellings.

## Cost and limits

With r moving positions there are 8r events
before removing constant charges. The sort and
sweep avoid recomputing all addresses at every
price change. Header byte copying during final
emission remains necessary. Address addition in
a port must be checked before narrowing.

[DWidthStudy](../DWidthStudy.lean) varies radix exponent, row count, repeat
placement and distance from a threshold. It
finds 10,593 roots across 10,320 cases. Repricing
once gives the wrong minimum on 536 cases.
The sample contains 273 cases with multiple
solutions. Return the least valid price even if
a larger self-consistent encoding also exists.

Replay [DWidth](Data/DWidth.csv) with `lake exe DWidthStudy | cmp - Research/Data/DWidth.csv`.
