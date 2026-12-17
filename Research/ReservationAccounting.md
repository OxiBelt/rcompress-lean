# A sharp linear probe bound

[ScanAccounting](../RCompress/Algorithms/Reservation/ScanAccounting.lean) uses the last append to identify the cursor with the parent of row v. Strict descent gives a parent at most v−1 for positive v. At zero the empty plan needs no probes. The first impossible capacity f satisfies f ≤ v. A successful table has v+1 entries including the seed and a failing run reaches size f. These costs charge a constant number of integer operations and one budget query per probe, plus initialization and row appends.

[NNWorkStudy](../Experiments/NNWorkStudy.lean) uses a write allowance that jumps at four-demand intervals in [NNWork](Data/NNWork.csv). The proof permits arbitrary monotone budget functions. Their evaluation cost, big integer arithmetic and physical array reallocation are separate from the probe count. Reproduce with `lake exe GrowthTableStudy NNWork | cmp - Research/Data/NNWork.csv`.
