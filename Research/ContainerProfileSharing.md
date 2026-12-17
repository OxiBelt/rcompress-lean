# Process payloads once for every layout interpretation

[PayloadOnce](../RCompress/Formats/Container/Profiles/PayloadOnce.lean) stores one payload state next to the combined layout monitor. The product fold projects to the ordinary payload fold and the independent layout fold. On successful completion the verdict and result can be shared. A verdict that accepts no profile yields no result, even if the payload operation by itself would accept.

[NKJoinStudy](../Experiments/NKJoinStudy.lean) uses a sink that counts completed chunks, records the flags and final size, and intentionally refuses a particular declared size. [NKJoin](Data/NKJoin.csv) compares one-byte delivery with four individual profile consumers. Shared evaluation applies to the same pure sink and inputs. Side effects, especially external publication before validation, require a separate contract. Reproduce with `lake exe ProfileArchiveStudy NKJoin | cmp - Research/Data/NKJoin.csv`.
