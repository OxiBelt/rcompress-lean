# A simultaneous layer for page coverage

[WidthTransform](../RCompress/Formats/Brotli/Snapshots/Order/WidthTransform.lean) gives each output lane the entire prior array as its read source. A set bit requests the partner at m XOR 2^k. The earlier-subset proof puts this partner below m. The previous layer holds counts at most the page count, so every decode uses only the stipulated counter range. The sum remains bounded because the two represented subfamilies are disjoint.

This provides an abstract parallel schedule. Arbitrary destination groups can read a frozen input. For N slots, it exposes N independent outputs per layer and costs a fresh N-slot output array in addition to the source. It leaves work distribution, vector access and synchronization to the target. Dropping the barrier between different bit layers can break the read contract.

[MOPassStudy](../Experiments/MOPassStudy.lean) compares with per-page predicates and checks all changed positions have the relaxed bit set. See [MOPass](Data/MOPass.csv). Reproduce with `lake exe ZetaLayersStudy MOPass | cmp - Research/Data/MOPass.csv`.
