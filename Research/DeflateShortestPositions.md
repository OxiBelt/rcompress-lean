# Classify the 92-bit optimum

[ShortPositions](../RCompress/Formats/Deflate/Coupled/ShortPositions.lean) defines a minimum by existence of a spelling at the price
and a universal inequality against other valid spellings. The
[lower bound](DeflateCoupledFloor.md) excludes smaller prices
even if the encoder changes both data trees. Every passing
position maps to a concrete [catalogue entry](DeflateShortHeaders.md).
A proof about the chosen entry alone would leave the other
direction unanswered.

[KCPositionsStudy](../KCPositionsStudy.lean) compares the 256-position predicate to catalogue membership.
The dash in [KCPositions](Data/KCPositions.csv) means there is no 92-bit witness. It says
nothing about whether a slightly longer bitstream fits in the
same number of bytes. Reproduce with `lake exe KCPositionsStudy | cmp - Research/Data/KCPositions.csv`.
