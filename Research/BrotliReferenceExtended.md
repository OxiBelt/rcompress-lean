# One extended configuration covers every needed high address

[WideChoice](../RCompress/Formats/Brotli/Reference/WideChoice.lean) uses a nine-bit symbol field and reaches 2^(w+4)−16 at extra width w. The active prefix contains 488 of the 512 theoretical symbols. The final admitted row uses 59 extra bits. Thus the chosen ceiling is a sufficient reach guarantee for this configuration. Other extended parameter pairs can name still larger values.

The upper envelope need only be tight where an ordinary address is unavailable. This avoids searching all large-window configurations in a future writer. Check the symbol cutoff before committing a code, even if the particular distance would fit a 63-bit bound.

[LULargeStudy](../LULargeStudy.lean) records the checks in [LULarge](Data/LULarge.csv). Reproduce with `lake exe LULargeStudy | cmp - Research/Data/LULarge.csv`.
