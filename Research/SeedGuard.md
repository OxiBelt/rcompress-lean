# Use both a policy limit and current availability

[BorrowedGuard](../RCompress/Algorithms/Seeds/BorrowedGuard.lean) proves the address condition from the live suffix and all bytes of the current batch. Always enforce the positive-distance rule, the format's maximum distance and availability together. The theorem covers the latter two tests. For any positive window the empty initial snapshot followed by a single literal provides a witness against checking physical capacity as a distance bound.

[NEReachStudy](../Experiments/NEReachStudy.lean) examines all initial lengths through w+2 for nine windows, seven output lengths and both in-range and deliberately excessive probes. [NEReach](Data/NEReach.csv) separates the two error modes. There are 27,936 legal reads in this population. These numbers characterize the constructed distribution only. Reproduce with `lake exe SeedStartStudy NEReach | cmp - Research/Data/NEReach.csv`.
