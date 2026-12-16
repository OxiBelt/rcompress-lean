# Three forced positions for a fixed classifier

For offsets shared by all templates, a pair differing only
at index j forces any fixed separating set to contain j.
[NibbleIndex](../RCompress/Formats/Deflate/Coupled/NibbleIndex.lean) certifies three pairs in the kernel.

| Origins | Only difference in the common eleven bytes |
|---|---:|
| 11 and 12 | 7 |
| 11 and 19 | 8 |
| 149 and 153 | 9 |

Sufficiency follows from the [classifier](DeflateNibbleClass.md).
The theorem allows arbitrary functions of the observed bytes
and repeated indices. Its comparison unit is one byte at one
fixed offset. A different question would count a multibyte
load as a single operation.

[KNIndexStudy](../KNIndexStudy.lean) compares all eleven bytes of each pair in [KNIndex](Data/KNIndex.csv).
The last two rows will constrain adaptive trees. Reproduce with `lake exe KNIndexStudy | cmp - Research/Data/KNIndex.csv`.
