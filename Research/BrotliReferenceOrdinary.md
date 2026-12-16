# Ordinary reach as a function of total distance fee

[OrdinaryEnvelope](../RCompress/Formats/Brotli/Reference/OrdinaryEnvelope.lean) discharges the finite upper bounds over 64 configurations and 25 possible extra widths. The formula is 0 below six bits, 16 at six or seven, 48 at eight, 2^(k−4)+80 from nine through 33, then 536,871,000 from 34 onward. Window bits are charged later.

The jump at nine comes from p=3 with NDIRECT=112. Raising NDIRECT to 120 enlarges the alphabet enough to cost an extra bit. Its payoff appears only at the very top of the ordinary range. The constructive inverse still has to cover every point between jumps.

[LUOrdinaryStudy](../LUOrdinaryStudy.lean) records the checks in [LUOrdinary](Data/LUOrdinary.csv). Reproduce with `lake exe LUOrdinaryStudy | cmp - Research/Data/LUOrdinary.csv`.
