# Recover the exact octets from a scalar image

[FieldInverse](../RCompress/Formats/Brotli/Scalars/FieldInverse.lean) splits the variable value back into the leading payload and six-bit pieces. Each follower is reassembled under its original high bits. The passthrough case returns its raw input. This also handles arbitrary fragments supplied by a proof, including a fragment too long for any single unit.

An encoder can compare full images for exact equality. Comparing only payload values would silently identify distinct high-bit patterns. [LSJoinStudy](../LSJoinStudy.lean) counts active and retained groups separately in [LSJoin](Data/LSJoin.csv). Reproduce with `lake exe LSJoinStudy | cmp - Research/Data/LSJoin.csv`.
