# A single-stream writer with an exact byte formula

[BackwardPayload](../RCompress/Formats/Zstd/Huffman/Pairs/BackwardPayload.lean) first specifies a recursion over literals from the end of the source. Each complete pair contributes one byte, and the empty and singleton cases both contribute one. The pair lemma commutes the recursion with the generic bit packer. This establishes a wire equality independently of reader behavior.

For one stream this length does not depend on which valid origin was chosen. That makes selection a description-price problem once the number of streams is fixed. This reference writer reverses the source explicitly, so it remains useful as a comparison for later fusion.

[KLReverseStudy](../KLReverseStudy.lean) compares bytes, regeneration and length in [KLReverse](Data/KLReverse.csv). Reproduce with `lake exe KLReverseStudy | cmp - Research/Data/KLReverse.csv`.
