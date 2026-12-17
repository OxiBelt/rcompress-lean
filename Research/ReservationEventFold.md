# Combine costs at serial packet boundaries

[StreamForecast](../RCompress/Algorithms/Reservation/StreamForecast.lean) sums growth events, initialized slots and write requests. It takes the largest single live allocation and the largest old-plus-new transient peak. This describes a serial process that releases its previous allocation before the next transfer. Parallel readers and outstanding asynchronous owners require a different peak model.

[OBFoldStudy](../Experiments/OBFoldStudy.lean) cuts the measured logs at each boundary on stored streams with one, three or eight data blocks followed by an explicit end. [OBFold](Data/OBFold.csv) includes cases where one raw block exceeds the active window. An empty aggregate costs zero. Reproduce with `lake exe GrowthQuoteStudy OBFold | cmp - Research/Data/OBFold.csv`.
