# An impossible pair with two genuine marginal witnesses

[ComponentProducts](../RCompress/Formats/Brotli/Segmentation/ComponentProducts.lean) uses the Shift output sequence [1,0,1,2], which has two cyclic descents, together with the identity Ferment map. Ferment identity is bijective, so joint feasibility would require cyclic order. The marginal checks do not carry this information.

The exact fixed-length difference is 233·22 − 4,997. The unrestricted difference is 236·24 − 5,256. [MCRankStudy](../Experiments/MCRankStudy.lean) retains the finite counterexample and separate counts in [MCRank](Data/MCRank.csv). Reproduce with `lake exe BrotliPhasesStudy MCRank | cmp - Research/Data/MCRank.csv`.
