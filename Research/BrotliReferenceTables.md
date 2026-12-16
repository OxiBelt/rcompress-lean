# Compile singleton controls and prefix books

[SingleTree](../RCompress/Formats/Brotli/Reference/SingleTree.lean) emits one block type per category, a literal mode with one context map value, a single unused literal, the chosen zero-insert command and the chosen explicit distance. Thirteen control bits, three four-bit singleton prefixes and the literal and command field widths of eight and ten account for 43 bits.

The distance field width still depends on the theoretical alphabet. An extended symbol ruled out at maximum extra bits cannot be activated even when its intended actual extra value is small. The guard proof enforces this before the body is assembled.

[LUTableStudy](../LUTableStudy.lean) records the checks in [LUTable](Data/LUTable.csv). Reproduce with `lake exe LUTableStudy | cmp - Research/Data/LUTable.csv`.
