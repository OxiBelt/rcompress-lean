# Efficient policies unreachable by weighted sums

[FullFrontiers](../RCompress/Algorithms/Reservation/FullFrontiers.lean) studies weights a,b ≥ 0 with a+b positive, minimizing a times terminal writes plus b times maximum excess. Integer coefficients include every rational ratio by rescaling. Ties count as selectable. At 119 the efficient pairs are (229,118), (230,117) and (233,113). To beat or tie both endpoints the middle choice would need a ≤ b and 4b ≤ 3a. This forces both coefficients to vanish.

At 2^24−16 there are four efficient choices. The [adjacent changes](ReservationAdjacent.md) are (1,1), (3,1) and (7,20) in additional writes and saved regret. Neither inner point is optimal for any admissible coefficient pair. Preserve explicit constraint queries when these choices matter.

[NVWindowStudy](../Experiments/NVWindowStudy.lean) tests coefficients zero through 32 except the all-zero pair in [NVWindow](Data/NVWindow.csv). Absence from that grid alone proves nothing about other coefficients. Reproduce with `lake exe GrowthWeightsStudy NVWindow | cmp - Research/Data/NVWindow.csv`.
