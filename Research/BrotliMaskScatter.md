# A bounded scatter of maxima

[MaxArray](../RCompress/Formats/Shared/Masks/MaxArray.lean) initializes one natural counter per possible source. A request updates its cell with a maximum. A request outside the array leaves the array unchanged. For actual file-derived requests, a separate proof places the index within bounds. Initial nonzero cells permit combining previously processed portions.

With B bindings and W possible names this takes W initializations and B logical indexed updates. The working array has W counters. An implementation that retains immutable snapshots after every update might copy the entire array. Keep one mutable owner or an equivalent bounded representation to realize the intended cost.

[MHIndexStudy](../Experiments/MHIndexStudy.lean) compares every cell with filtering by key followed by a direct maximum. It also verifies reversed input, half-trace resumption and unchanged capacity in [MHIndex](Data/MHIndex.csv). The long synthetic traces exercise the general fold outside the file-size profile. Reproduce with `lake exe SharedPoolStudy MHIndex | cmp - Research/Data/MHIndex.csv`.
