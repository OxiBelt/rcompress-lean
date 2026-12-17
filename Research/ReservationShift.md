# Binary growth as two shifts

[GrowthShifts](../RCompress/Algorithms/Reservation/GrowthShifts.lean) specializes the [iterated adjunction](ReservationIterate.md) to H(x) = 2(x+1). Adding two to the starting capacity converts ascent to doubling. Adding one converts the inverse into halving while there is still positive capacity. The depth bound matters. Further shifts would give zero while the shifted parent of zero remains one.

[NVPowerStudy](../Experiments/NVPowerStudy.lean) checks both directions for each in-range count in [NVPower](Data/NVPower.csv). The arithmetic uses unbounded integers. A fixed-width implementation must establish bounds on intermediate values even when the returned index fits. Reproduce with `lake exe GrowthShiftStudy NVPower | cmp - Research/Data/NVPower.csv`.
