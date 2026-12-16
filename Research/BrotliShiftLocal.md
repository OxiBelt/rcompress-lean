# Match complete and truncated scalar operations

[UnitAgreement](../RCompress/Formats/Brotli/Scalars/UnitAgreement.lean) proves separate theorems for truncation and complete input. The complete case uses the leader partition and arithmetic on the follower tags. The short case only needs the mismatch between requested and supplied length.

This proof covers arbitrary octets. A streaming implementation must distinguish a temporary chunk end from the true end of the word. Delay the last incomplete group until the word ends or its remaining bytes arrive. [LSScalarStudy](../LSScalarStudy.lean) records complete, short and changed counts in [LSScalar](Data/LSScalar.csv). Reproduce with `lake exe LSScalarStudy | cmp - Research/Data/LSScalar.csv`.
