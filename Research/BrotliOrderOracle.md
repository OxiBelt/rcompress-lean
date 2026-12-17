# Factorial cross-check for the exact subset solution

[PermutationOracle](../RCompress/Formats/Brotli/Snapshots/Order/PermutationOracle.lean) uses the existing permutation enumeration from the probe-order proof. Its membership theorem is independent of the subset grid. Directly score every order, select a maximum and compare both maximizing witnesses. Each witness is an eligible candidate in the other optimization problem, which establishes equality of the optimum values.

Use the factorial enumerator for tiny tests. At fifteen labels there are 1,307,674,368,000 complete permutations. The subset grid needs 32,768 cells and 245,760 extension alternatives before charging for rewards. Neither figure includes the cost of materializing a dictionary representation.

[MMEvalStudy](../Experiments/MMEvalStudy.lean) compares both scores, independently rescores the compact witness and checks its presence in the complete list through eight labels. Equal-price disagreements in [MMEval](Data/MMEval.csv) remain valid outcomes. Reproduce with `lake exe OrderLinksStudy MMEval | cmp - Research/Data/MMEval.csv`.
