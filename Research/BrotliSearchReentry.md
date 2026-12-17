# A real gap in strict activation when classes share setup

[SoleReentry](../RCompress/Formats/Shared/Search/Share/SoleReentry.lean) considers a list of rank counts and eligible requests per batch. A family pays setup W once. A subfamily cannot increase from a low total after two batches without containing the exceptional term. That term alone contributes the volume at W=2, so every volume above two is sufficient.

The explicit workload uses one rank and one request for its first class and three ranks with nine requests for its second. Its strict opening set is exactly batch one together with all batches from three onward. This counterexample survives the individual interval theorem because the setup is shared.

[LZReturnStudy](../Experiments/LZReturnStudy.lean) records the checks in [LZReturn](Data/LZReturn.csv). Reproduce with `lake exe BrotliFileStudy LZReturn | cmp - Research/Data/LZReturn.csv`.
