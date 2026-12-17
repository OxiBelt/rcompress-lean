# Derivation of both extreme rewards

[WeightedReward](../RCompress/Formats/Brotli/Snapshots/Order/WeightedReward.lean) proves linearity of the sum over prefix rewards without any assumption of independence between pages. Prior savings plus P is fixed by the number of preceding groups and the alphabet width. The terminal savings plus w equals that width. The weighted savings and corresponding cost therefore add to a constant independent of the permutation.

The left search uses weights (5,4) and the right uses (5,1). Both use integer comparisons and the same predecessor graph. A tie in one weighted objective is safe because the coordinate pair is then fixed. Arbitrary ties of the earlier unweighted total may change the price when the final page is short.

[MPGenerateStudy](../Experiments/MPGenerateStudy.lean) compares both outputs with the coordinate tuples of every permutation through seven labels. [MPGenerate](Data/MPGenerate.csv) identifies when the requested optima differ. Reproduce with `lake exe TailObjectivesStudy MPGenerate | cmp - Research/Data/MPGenerate.csv`.
