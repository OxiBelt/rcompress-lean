# The exact byte certificate for four-stream admission

[FourCertificate](../RCompress/Formats/Zstd/Huffman/Pairs/FourCertificate.lean) defines a certificate against the full generic decoder. Every same-length byte string that agrees with the observed values must still succeed. If a required position is absent, changing it to a rejecting value preserves the whole transcript but forces failure. If all ten are present, the local tests suffice.

This proves a pointwise minimum of ten byte observations, including for deterministic adaptive tests whose accepting path must certify its decision. A length check can reject some inputs before any probe. The lower bound counts observed bytes, so a wider load may cover several in one instruction. Cached metadata, checksums and regenerating the contents are different problems.

A future implementation can dispatch a validation-only operation to the array predicate, retain an ordinary data path, and test that changes to interior data alter output even when admission succeeds. [KLCoverStudy](../KLCoverStudy.lean) records the zero-interior and required-position experiments in [KLCover](Data/KLCover.csv). Reproduce with `lake exe KLCoverStudy | cmp - Research/Data/KLCover.csv`.
