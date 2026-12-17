# Exact cost of the first feasible hit

[FirstHit](../RCompress/Algorithms/Reservation/FirstHit.lean) starts at i with k remaining rows and reads at most k prices. On success at j it returns j, F(j) and the incoming counter plus j−i+1. On exhaustion it returns the size sentinel and charges size−i. Each successful check preserves the price just read for the append. The tail recursion decreases explicit fuel.

[NNScanStudy](../Experiments/NNScanStudy.lean) compares the scan with list search at every starting offset of the synthetic arrays in [NNScan](Data/NNScan.csv). Those arrays isolate search mechanics and need not arise from any compression budget. The proof relating a hit to a valid growth plan requires a correct input table. Reproduce with `lake exe GrowthTableStudy NNScan | cmp - Research/Data/NNScan.csv`.
