# Cache canonical source and target summaries

[SignatureIndex](../RCompress/Formats/Brotli/Scalars/SignatureIndex.lean) prepares the partition once and retains a normalized word, the modulus and the original phase. Compute the target summary with the same mode. A key comparison and one modular test suffice to return the complete progression.

[LSReuseStudy](../LSReuseStudy.lean) keeps three 128-word workloads separate in [LSReuse](Data/LSReuse.csv). Each bank requires 1,536 normalized bytes per mode before metadata, container overhead or interning. The all-groups ASCII workload has twelve distinct keys. The wide workload has only two. Its much lower success rate among equal keys makes a phase filter important. Bucket count alone is a poor proxy for verification work. Reproduce with `lake exe LSReuseStudy | cmp - Research/Data/LSReuse.csv`.
