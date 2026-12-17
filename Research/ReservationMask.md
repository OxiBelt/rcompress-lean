# Direct extraction of all retained indices

[BitPositions](../RCompress/Algorithms/Reservation/BitPositions.lean) applies [the bit test](ReservationKeep.md) exactly once at each index. Mapping the shift formula to just those surviving indices preserves the original ordering and removes all duplicate parents. For the zero ceiling the position list is empty, with the sole empty policy handled separately.

[NVFilterStudy](../Experiments/NVFilterStudy.lean) compares both lists with the [generic frontier](ReservationCanonical.md) in [NVFilter](Data/NVFilter.csv). The direct mask avoids creating a history merely to price and discard it. This does not reduce the required number of records for any given output. Reproduce with `lake exe GrowthShiftStudy NVFilter | cmp - Research/Data/NVFilter.csv`.
