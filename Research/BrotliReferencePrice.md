# An exact ordinary price oracle without enumeration

[OrdinaryMinimum](../RCompress/Formats/Brotli/Reference/OrdinaryMinimum.lean) combines the endpoint lower bound for any competing index with an inverse bounded at every reachable fee. The proof covers cache, direct and extra-bit alternatives. A test at one endpoint would leave holes possible within a band. The quantification over d removes that uncertainty.

At a fixed budget, one can reject above the endpoint. At a fixed address, select the band and price the concrete symbol. The theorem addresses only the distance part of the singleton grammar, before the window, block and command fields.

[LUCheaperStudy](../LUCheaperStudy.lean) records the checks in [LUCheaper](Data/LUCheaper.csv). Reproduce with `lake exe LUCheaperStudy | cmp - Research/Data/LUCheaper.csv`.
