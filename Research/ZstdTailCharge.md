# The bit price of a reserved FSE unit

[CountCharges](../RCompress/Formats/Zstd/Huffman/Reduction/CountCharges.lean) prices the bounded code for x+1 with remaining mass m. The cutoff splits the possible widths into two neighboring values. For the reserved unit x = −1, the encoded integer is zero. At a power boundary its length still agrees with floor(log₂(m+2)).

The one-bit spread is the useful inequality. Moving multiple positive counts into one can raise the fee of the first count, but that rise is at most one bit. The replacement proof must show that a removed field pays for it.

[KOChargesStudy](../KOChargesStudy.lean) reports the cutoff and minimum and maximum charges in [KOCharges](Data/KOCharges.csv). Reproduce with `lake exe KOChargesStudy | cmp - Research/Data/KOCharges.csv`.
