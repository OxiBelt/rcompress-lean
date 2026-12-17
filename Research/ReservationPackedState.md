# One shared price and read counter

[MarkedState](../RCompress/Algorithms/Reservation/MarkedState.lean) keeps the cost marks and five scalars. The live cursor's price doubles as the cumulative bit-read count by the [packed scan equation](ReservationPriceScan.md). The state also keeps the target size, greatest price, cursor index and number of predecessor tests. On success the new greatest price is the winning cost plus the requested capacity. Appending its mark gives exactly floor(F(v)/64)+1 words for a completed prefix through v.

[NPStateStudy](../Experiments/NPStateStudy.lean) checks each state transition against a dense reference in [NPState](Data/NPState.csv). The stopped rows show the state immediately before an unsuccessful extension, excluding the failed scan itself. Use the final loop result to price rejection. Reproduce with `lake exe GrowthMarksStudy NPState | cmp - Research/Data/NPState.csv`.
