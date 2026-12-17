# Page-family contracts for the last-page problem

[PageFamily](../RCompress/Formats/Brotli/Snapshots/Order/PageFamily.lean) introduces a family of preceding label groups and one terminal group. At this stage preceding groups carry the price of one full page of the chosen size. They need only specify which labels occur, with repetitions permitted. Physical row splitting is proved separately. Validity requires every original label to be below n. A winner must be a permutation of all n labels and have price no greater than any other permutation.

The two width coordinates use the independent rank operation directly. The sum of the prior widths and last width equals the ordinary sum on the concatenated family. Each coordinate has a separate savings identity, so coefficients may be chosen independently.

[MPFamilyStudy](../Experiments/MPFamilyStudy.lean) enumerates orders and records the lowest total width, lowest prior width and physical-price range in [MPFamily](Data/MPFamily.csv). Different minima may occur at different permutations. Reproduce with `lake exe TailObjectivesStudy MPFamily | cmp - Research/Data/MPFamily.csv`.
