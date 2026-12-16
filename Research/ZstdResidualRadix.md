# A 47-bit position-specific layout

## Use the current alphabet sizes

Index ordinary distances by themselves and use the next
available value only when the exceptional distance exists.
Write A and B for the literal and sequence class counts at
the current position. Rank literal digit x, sequence digit
y and delayed state z by x + A(y + Bz).

[ResidualRadix](../RCompress/Formats/Zstd/Joint/ResidualRadix.lean) proves the mixed-radix range and inverse laws, then
uses the [sharp product envelope](ZstdResidualMaximum.md).
For i plus the number of suffix tokens at most 131,072,
the packed image fits 47 bits. This condition follows from
the stronger bound on the represented source bytes.
The source class and position are shared across each row.

## Packing tradeoff

[ZDigitsStudy](../ZDigitsStudy.lean) recovers all 432 layouts and checks the number of
distinct slots against the [49-bit version](ZstdResidualProfile.md).
Reproduce [ZDigits](Data/ZDigits.csv) with `lake exe ZDigitsStudy | cmp - Research/Data/ZDigits.csv`. Unlike that fixed-field version
the inverse now needs two quotient and remainder pairs at
row-specific divisors. A future table may use only equality
of packed keys on its hot path. Whether this improves
hardware behavior is an open question.

These two bits alone save no whole byte over the fixed
fields when each value is rounded up separately. To cross
the five-byte boundary, stronger correlations are needed.
