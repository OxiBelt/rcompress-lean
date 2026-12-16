# A common contract for direct and FSE methods

[RivalPrices](../RCompress/Formats/Zstd/Huffman/Alternating/RivalPrices.lean) associates a relation, a quote and a writer with each method. The relation admits alternate padding and terminal states. It is intentionally wider than equality with the writer. The key property is that any related byte string forces a successful quote no greater than its length.

A selector can mix methods under one comparison, retaining the method identifier and winner price. Even if only one writer per method is kept, the lower bound still covers all its legal spellings.

[KMChoiceStudy](../KMChoiceStudy.lean) retains unavailable entries explicitly and checks unread bytes in [KMChoice](Data/KMChoice.csv). Reproduce with `lake exe KMChoiceStudy | cmp - Research/Data/KMChoice.csv`.
