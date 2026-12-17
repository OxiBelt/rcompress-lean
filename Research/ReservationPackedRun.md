# Completing or rejecting a packed run

[MarkedBuild](../RCompress/Algorithms/Reservation/MarkedBuild.lean) extends the [simulation](ReservationPackedState.md) for as many requested iterations as remain. If the next row fails at f the bit cursor reaches F(f−1), every earlier capacity was attainable and the reported predecessor probes equal the dense count. The error retains the word count and number of bit probes after the final search, without retaining the array.

[NPRunStudy](../Experiments/NPRunStudy.lean) checks both solvers for the same profiles and rebuilds the previous attainable prefix on every failure in [NPRun](Data/NPRun.csv). That extra rebuild belongs only to the experiment. A request for zero succeeds with a single marked root. Reproduce with `lake exe GrowthMarksStudy NPRun | cmp - Research/Data/NPRun.csv`.
