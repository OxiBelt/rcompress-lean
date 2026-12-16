# A costly change must buy a strictly more valuable table

[CreditGrowth](../RCompress/Formats/Zstd/Templates/Schedule/Robust/CreditGrowth.lean) takes the full plain path as an admissible witness that keeps the incoming state. For a protected exit different from that state, the old state's benefit is at most the strongest remaining rival S. The strict protective rule gives P+S < D, and the new table has credit D+P. Combining those bounds absorbs twice the immediate excess over plain.

A protected path retaining the same table costs at most plain because the plain path already meets the terminal preference. A neutral witness at equal cost makes no change. A positive expansion d thus requires a credit rise of at least 2d+1, which restricts repeated expansion.

[KRDriftStudy](../KRDriftStudy.lean) records the observed maxima by incoming credit in [KRDrift](Data/KRDrift.csv). Reproduce with `lake exe KRDriftStudy | cmp - Research/Data/KRDrift.csv`.
