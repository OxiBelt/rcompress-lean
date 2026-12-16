# Price the whole literal section before building it

[DeferredOffer](../RCompress/Formats/Zstd/Templates/DeferredOffer.lean) computes the tagged description price numerically when fresh. Add stream size and the literal header fee. An offer carries the selected next tree and a suspended writer. On an exact tie retain the incumbent. This permits an encoder to postpone materializing both the compressed header and the paired literal data.

The local guarantee concerns the selected section and its validity. Changing the chosen tree can affect later blocks. A complete scheduling comparison must propagate the chosen state beyond this offer.

[KPFeesStudy](../KPFeesStudy.lean) compares predicted and realized fees across the alphabet in [KPFees](Data/KPFees.csv). Reproduce with `lake exe KPFeesStudy | cmp - Research/Data/KPFees.csv`.
