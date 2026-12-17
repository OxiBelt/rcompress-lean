# Distinct amounts of equally identified history

[AmbiguousStream](../RCompress/Formats/Zlib/Preset/AmbiguousStream.lean) proves the zero-prefix identity by induction on its length. Starting from the Adler initial state, each zero advances the second sum by one. A full modulus restores both components. Attaching arbitrary original bytes gives equal final identifiers. Just beyond the original suffix the shorter history has no byte, whereas the longer one supplies zero.

Treating missing bytes as ordinary zeros would lose this distinction. The first position beyond available history produces failure under one preset and a legal match under the other when the position is exposed. The independent no-guess theorem uses the two-success case to exclude a universal single output selected without the caller's choice.

[NAStrictStudy](../Experiments/NAStrictStudy.lean) tests all eight windows and common lengths through 32,768. [NAStrict](Data/NAStrict.csv) gives both dictionary sizes and the minimum raw and wrapper sizes. Reproduce with `lake exe PresetWitnessStudy NAStrict | cmp - Research/Data/NAStrict.csv`.
