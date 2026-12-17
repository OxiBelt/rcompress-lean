# Widths as a cumulative directory

[ThinHeader](../RCompress/Formats/Brotli/Snapshots/Pages/ThinHeader.lean) scans nonnegative widths by addition. Omit the leading zero, which the reader supplies implicitly. Store the remaining cumulative values as a narrow vector. Their largest value is the final sum. With B pages and S total width the array requires ceil(B times the significant width of S divided by eight) bytes.

The scheme often shrinks a directory of absolute byte addresses. For now it returns a sum in width units. A separate scaling theorem is needed before using that result as an address. A zero total uses no directory bytes while preserving the count outside the payload.

[MLArrayStudy](../Experiments/MLArrayStudy.lean) generates every vector of zero to seven widths in the range zero to four. It compares adjacent differences to the original widths and the actual packed array size to the cost formula in [MLArray](Data/MLArray.csv). Reproduce with `lake exe LabelEndpointsStudy MLArray | cmp - Research/Data/MLArray.csv`.
