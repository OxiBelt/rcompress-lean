# Attaining an exact rational write rate

[RationalPrices](../RCompress/Algorithms/Reservation/RationalPrices.lean) proves that multiplying the memory numerators and denominator by m scales the effective speed by m. For d < a the refined traffic numerator r must satisfy a²m ≤ r(a−d). Taking m = a−d gives the least numerator a² on that refined scale and the exact rate a²/(d(a−d)). This argument preserves the physical memory bounds. It avoids any floating point approximation.

[NMTariffStudy](../Experiments/NMTariffStudy.lean) compares exact and rounded prices in [NMTariff](Data/NMTariff.csv). At h/d = 127/64 and p/d = 191/64 the original scale needs 257/64, while refinement attains 16129/4032. Record the rate separately from the permitted representation of a budget. Reproduce with `lake exe ReservationCurveStudy NMTariff | cmp - Research/Data/NMTariff.csv`.
