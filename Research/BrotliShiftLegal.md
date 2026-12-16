# Characterize the legal fixed fields

[PayloadRebuild](../RCompress/Formats/Brotli/Scalars/PayloadRebuild.lean) enforces two bits per follower tag. A passthrough description must itself decode as passthrough. Otherwise a caller could label active raw bytes as inert and break the inverse law.

Use the theorem to replace carry propagation across individual bytes by a width-specific modular add followed by masks and shifts. This licenses a representation change. It gives no cycle estimate. [LSReadStudy](../LSReadStudy.lean) includes all 64 tag triples for each selected four-byte leader in [LSRead](Data/LSRead.csv). Reproduce with `lake exe LSReadStudy | cmp - Research/Data/LSRead.csv`.
