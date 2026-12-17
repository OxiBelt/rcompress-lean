# Bounded scalar successor search

[SuccessorBit](../RCompress/Algorithms/Reservation/SuccessorBit.lean) scans the half-open interval [i,i+k) with explicit fuel k, returning the position and updated meter. The proof uses an independent first-hit premise, namely a positive bit after a run of zeros within the requested range. A separate induction covers the wholly empty case. Zero length performs no reads, even at a set bit.

[NPNextStudy](../Experiments/NPNextStudy.lean) checks sparse, empty, boundary-heavy and full patterns in [NPNext](Data/NPNext.csv). The reference searches a sorted list of positions. This baseline charges individual scalar bit probes and excludes word-level parallel scans. Reproduce with `lake exe GrowthMarksStudy NPNext | cmp - Research/Data/NPNext.csv`.
