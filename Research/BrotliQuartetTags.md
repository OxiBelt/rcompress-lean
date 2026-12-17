# A complete four-byte alphabet

[FourOctetClass](../RCompress/Formats/Brotli/Segmentation/FourOctetClass.lean) asks how much of a byte a boundary classifier must preserve. Use classes 0 through 4 on the half-open intervals cut by 192, 224, 240 and 248. The paired numbers of additional bytes requested by Shift and Ferment are (0,0), (1,1), (2,2), (3,2) and (0,2). In particular the top eight bytes need their own class. No validation of text encoding is assumed.

For bytes in increasing input order form the sum of the four digits times 1, 5, 25 and 125. Four classifications and a fixed multiply-add chain address every pattern. The proof checks all 256 byte cases and gives a canonical input for each of the 625 indices. Use the representatives 65, 192, 224, 240 and 248 only to build the table. Keep a separate view of the original bytes for edits.

[MFCodeStudy](../Experiments/MFCodeStudy.lean) probes the substitution rule at every position, broken down by the most significant digit in [MFCode](Data/MFCode.csv). The payload mismatch column rules out overwriting source bytes with their representatives. Reproduce with `lake exe BrotliTilesStudy MFCode | cmp - Research/Data/MFCode.csv`.
