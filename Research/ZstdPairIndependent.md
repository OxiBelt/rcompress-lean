# Expanding each physical byte without a bit cursor

[ParallelPairs](../RCompress/Formats/Zstd/Huffman/Pairs/ParallelPairs.lean) expands one byte to two restored codes in low-then-high order. This unconditionally expands the marker too. Retain the first n values of the physical expansion and reverse their order. Even n discards two values and odd n discards one. Checking the marker is essential before committing output.

An implementation may issue independent masks, shifts and offset additions for a vector of resident bytes. Write into the matching destination range in reverse order or permute lanes before storing. At the tail, mask unwanted elements before writing to a bounded destination. The theorem uses an intermediate list, so it does not itself establish safe native overstores.

[KLWaveStudy](../KLWaveStudy.lean) compares trimmed groups and records final-byte admission in [KLWave](Data/KLWave.csv). Reproduce with `lake exe KLWaveStudy | cmp - Research/Data/KLWave.csv`.
