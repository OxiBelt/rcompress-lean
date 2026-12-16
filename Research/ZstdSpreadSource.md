# Reusing inverse indices after suffix replacement

[RetainedCells](../RCompress/Formats/Zstd/Huffman/Reduction/RetainedCells.lean) packages the exchange with its accuracy and two fitted distributions. Both suffixes consume the residual mass after the signed counts. The scatter result recovers exactly the same ordered positions. These positions, together with the unchanged symbol frequency, determine the inverse index.

This permits reuse of the numeric predecessor data for the first two symbols across an equivalence class. Other rows can differ. Never reuse the same assumption for a third observed symbol without a separate projection proof.

[KOSourceStudy](../KOSourceStudy.lean) compares source vectors including rare initial symbols in [KOSource](Data/KOSource.csv). Reproduce with `lake exe KOSourceStudy | cmp - Research/Data/KOSource.csv`.
