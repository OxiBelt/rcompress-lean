# Isolate carries between adjacent logical fields

[SeparatedAddition](../RCompress/Formats/Brotli/Segmentation/SeparatedAddition.lean) proves that under the local no-carry condition, dropping entire low fields commutes with addition. Reducing to the next field then needs no correction term. The second lemma shows that doubling the field width provides sufficient room without per-field comparisons.

Fifteen plus one in the low nibble changes the adjacent high nibble. [MCCarryStudy](../Experiments/MCCarryStudy.lean) separates disagreement anywhere from disagreement in field one in [MCCarry](Data/MCCarry.csv). Implementations must establish the carry invariant at each packed stage. Reproduce with `lake exe BrotliPhasesStudy MCCarry | cmp - Research/Data/MCCarry.csv`.
