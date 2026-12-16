# Exclude 176 literal values and cap every short book

[BudgetBand](../RCompress/Formats/Deflate/Coupled/BudgetBand.lean) inverts the physical header and composes the
[height](DeflateHeightBands.md), [cost](DeflateCapacityCases.md)
and [placement](DeflateMarkedZone.md) results. With at least
two seeds and a large quota, the distance support either consumes
eight active slots or a short zero command consumes quota without
adding live slots. The single seed case follows instead from the
[uniform segment](DeflateUniformSupport.md).

Consequently every short spelling has at most 16 live literal
or length slots including the end marker. Every byte outside
0–14, 103–152 and 241–255 costs at least 97 bits, hence at
least 13 bytes. This quantifies over the original grammar,
including all legal transmitted tree counts and repetitions.

[KCFitStudy](../KCFitStudy.lean) reports conservative bit and byte floors alongside
actual training prices in [KCFit](Data/KCFit.csv). A lower bound of 93 or 97
does not by itself imply an encoding at that bit count. Reproduce with `lake exe KCFitStudy | cmp - Research/Data/KCFit.csv`.
