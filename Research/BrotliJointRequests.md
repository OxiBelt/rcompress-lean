# Five symbols suffice for both boundary walkers

[BothWidths](../RCompress/Formats/Brotli/Segmentation/BothWidths.lean) encodes the two functions as 27 times the four-state table plus the three-state table. There are 6,912 possible raw codes before reachability filtering. Use each pair below as the numbers of additional reserved bytes if both walkers start at this octet.

| Byte range | Shift | Ferment |
|---|---:|---:|
| 0 to 191 | 0 | 0 |
| 192 to 223 | 1 | 1 |
| 224 to 239 | 2 | 2 |
| 240 to 247 | 3 | 2 |
| 248 to 255 | 0 | 2 |

The widths follow the [Brotli transforms](https://www.rfc-editor.org/rfc/rfc7932.html#section-8) and the [extra Shared Brotli transforms](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.1.1). A shared byte constrains both requests. Pairing two arbitrary independent request sequences enlarges the language.

[MCPairStudy](../Experiments/MCPairStudy.lean) records the checks in [MCPair](Data/MCPair.csv). Reproduce with `lake exe BrotliJointStudy MCPair | cmp - Research/Data/MCPair.csv`.
