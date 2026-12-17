# Choose a direction independently per transform class

[DualSearch](../RCompress/Formats/Shared/Search/DualSearch.lean) isolates a core once per class before invoking either prepared directory. If the policy chooses words, store the rank table. If it chooses transforms, store projected word positions and the rank list. The initial policy compares the population to the class's rank count.

There are five classes of sizes 128, 64, 32, 16 and 15 in [LWDual](Data/LWDual.csv) from [LWDualStudy](../Experiments/LWDualStudy.lean). The experiment queries every generated positive and two perturbations. The equal-size tie goes to word scanning by convention. The semantic theorem permits a different tie policy. Reproduce with `lake exe BrotliSearchStudy LWDual | cmp - Research/Data/LWDual.csv`.
