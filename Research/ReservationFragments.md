# Split a backward interval at 64-bit boundaries

[WordIntervals](../RCompress/Algorithms/Reservation/WordIntervals.lean) consumes the half-open interval [high−n, high) in reverse. When n > 0 the final word is floor((high−1)/64). Remove k = min(n, 1+(high−1) mod 64) bits. This selects at least one bit and no more than the 64 lanes of that word. Repeating consumes exactly 1+floor((high−1)/64)−floor((high−n)/64) pieces. For zero length no access is required.

[NRLaneStudy](../Experiments/NRLaneStudy.lean) tests every length up to each selected endpoint in [NRLane](Data/NRLane.csv). The endpoints cover both sides of multiple 64-bit boundaries. Check n ≤ high before translating subtractions to machine indices. Reproduce with `lake exe GrowthWordsStudy NRLane | cmp - Research/Data/NRLane.csv`.
