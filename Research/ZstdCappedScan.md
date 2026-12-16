# One ledger for any premium cap

[CappedLedger](../RCompress/Formats/Zstd/Templates/Schedule/Robust/CappedLedger.lean) computes the ranking once. Compare its added cost with b. On success recover the path for the chosen exit and use the reported premium and risk. On failure take the reverse common ticket, the plain minimum computed from its saving and the largest possible exposed benefit.

Keep all these decisions on the same ledger snapshot. An implementation can present the caller with both alternatives before emitting any blocks. The proof covers the case of an unaffordable improvement as well as equality with the cap.

[KRFastStudy](../KRFastStudy.lean) compares the reconstructed block lengths, minimum and selected prices in [KRFast](Data/KRFast.csv). Reproduce with `lake exe KRFastStudy | cmp - Research/Data/KRFast.csv`.
