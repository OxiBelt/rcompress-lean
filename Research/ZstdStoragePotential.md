# A two-phase allowance for early commitments

[TwoStepPotential](../RCompress/Formats/Zstd/Templates/Schedule/Robust/TwoStepPotential.lean) uses i prior cuts and credit c. Start with 3 floor(max(i−1,0)/2). For zero credit add zero. For positive credit on an odd index add floor((c−1)/2). On even indices add the larger of this value and five. This accounts for alternating high-credit installations and low-credit resets.

For each non-final batch the old potential plus the chosen price is bounded by the plain price plus the new potential. An already installed table must stay present. At index zero the incoming state must be empty. With old credit 14, new credit 5 and price 62 against plain 63, the local growth rule holds but the zero-index potential fails. Carrying a table from another unit requires charging its initial potential separately.

[KRBankStudy](../KRBankStudy.lean) records tight comparisons and excluded failures in [KRBank](Data/KRBank.csv). Reproduce with `lake exe KRBankStudy | cmp - Research/Data/KRBank.csv`.
