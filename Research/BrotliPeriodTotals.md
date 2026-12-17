# An exact unrestricted scan of the standard dictionary

[PeriodTotals](../RCompress/Formats/Brotli/Snapshots/Order/PeriodTotals.lean) charges 2^n cells and n times 2^n divided by two choices for each actual optimizer call. The absolute bound combines the maximum alphabet with 4,095 useful units and three searches per unit. Even at this small alphabet a 32-bit counter could overflow when accumulating transitions. Use a wider aggregate if all periods are eligible.

[MQLimitsStudy](../Experiments/MQLimitsStudy.lean) visits useful units in increasing order. It rejects 1,501 of 1,667 units by the evolving incumbent, assesses 166 and makes 200 solver requests. All 13,504 emitted entries were loaded back. The 1,276 bytes cover book and ordinal payloads. The log charges repeated label visits to construct bounds separately. The one-call reference column would spend 4,355,682 cells even before accounting for second and third queries. That column models a single solve per eligible period.

The 15-symbol row at word length eight alone takes 327,680 optimizer cells. Its 24-position period retains 176 bytes instead of 180 at the best dyadic period. Word lengths eleven and thirteen each save nine bytes. [MQLimits](Data/MQLimits.csv) shows the full distribution, including unchanged rows. Reproduce with `lake exe ScreenTotalsStudy MQLimits | cmp - Research/Data/MQLimits.csv`.
