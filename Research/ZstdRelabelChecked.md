# Require a complete, accepted single standard frame

[CheckedRewrite](../RCompress/Formats/Zstd/Catalogue/Relabel/CheckedRewrite.lean) parses exactly one standard frame and checks it with the ordinary bounded decoder. It then performs a prefix rewrite. This validates actual output, including a supplied checksum. The source and destination policies can have different maximum window settings. Both must admit the frame and use the same window interpretation.

[NIGuardStudy](../Experiments/NIGuardStudy.lean) checks complete commands and independently malformed variations in [NIGuard](Data/NIGuard.csv). The equivalence criterion is deliberately global over source effects. Completeness is relative to that conservative criterion. The reference validation can regenerate a whole output before patching. Use the separately proved shortcut only where source acceptance and boundaries are already known. Reproduce with `lake exe RelabelHeaderStudy NIGuard | cmp - Research/Data/NIGuard.csv`.
