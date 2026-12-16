# Emit aligned pairs without a general bit writer

[NibbleBody](../RCompress/Formats/Deflate/Coupled/NibbleBody.lean) proves the two final forms explicitly. With no
unwritten input, packing four terminal bits gives the same
byte as pairing 15 with zero. With one remaining literal,
the terminator fills the high half. The inductive step
removes two literal codes by the [suffix-preserving packing
law](DeflateNibblePack.md).

Alignment makes the packed lead independent of this payload.
For n input bytes the wire length is the tier's lead size
plus floor(n / 2) + 1. This is a byte identity, including
zero padding from this particular encoder.

[KNBlockStudy](../KNBlockStudy.lean) compares serialized bytes at nine starts and 17 lengths,
including boundaries around 258. [KNBlock](Data/KNBlock.csv) records lead and
payload sizes separately. Reproduce with `lake exe KNBlockStudy | cmp - Research/Data/KNBlock.csv`.
