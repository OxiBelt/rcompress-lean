# Strictly sorted cost pairs

[ProfileSize](../RCompress/Algorithms/Reservation/ProfileSize.lean) uses the [canonical equality](ReservationCanonical.md) to rule out coincident parents at two retained indices. Rising parents have strictly increasing bills F(j). Since the retained jump equals k+1, their actual loss v−k−1 strictly decreases. The output length is at most max(1,L(v)), with the extra one covering the empty target.

[NUSizeStudy](../Experiments/NUSizeStudy.lean) visits several positions in each selected depth range in [NUSize](Data/NUSize.csv). A list of L histories of length L can require L² output cells. At 2^127 the controls demonstrate this with 16,129 event entries. Symbolic controls stress the formula irrespective of whether such a window is physically possible. Reproduce with `lake exe GrowthFrontierStudy NUSize | cmp - Research/Data/NUSize.csv`.
