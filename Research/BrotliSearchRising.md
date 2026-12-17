# Only one low term can still rise after two queries

[RisingCredit](../RCompress/Formats/Shared/Search/Share/RisingCredit.lean) starts from the scan saving (W−1)TQ. With W≥2, T≥1 and Q≥2, keeping this product at most W forces equality in the integer bounds. One repetition rate and one batch count can realize Q=2 after the first batch.

If a total over classes rises, at least one of its terms must have risen. The proof also bounds that term by its earlier total. This will prevent a positive contribution elsewhere from hiding the exceptional tie.

[LZRiseStudy](../Experiments/LZRiseStudy.lean) records the checks in [LZRise](Data/LZRise.csv). Reproduce with `lake exe BrotliFileStudy LZRise | cmp - Research/Data/LZRise.csv`.
