# An optimal order from optimal predecessors

[OptimalExtension](../RCompress/Formats/Brotli/Snapshots/Order/OptimalExtension.lean) assumes a solved cell after deleting each candidate label. The terminal reward depends only on the current set. Choose the predecessor with greatest accumulated reward, add the terminal reward once and record the newly selected label. The induction contract tracks both legality and objective attainment. This maximization is justified only for rewards additive over the prefix sets.

A deterministic maximum fixes a reproducible witness at ties. The objective theorem permits other maximizing witnesses. If a later stage has costs depending on the internal order of the prefix, include that state in its solver before relying on this recurrence.

[MMOptimalStudy](../Experiments/MMOptimalStudy.lean) constructs each predecessor by full permutation enumeration, then compares the extension with the complete order oracle. See [MMOptimal](Data/MMOptimal.csv) for both the number of predecessor problems and the number of full alternatives. Reproduce with `lake exe OrderGridStudy MMOptimal | cmp - Research/Data/MMOptimal.csv`.
