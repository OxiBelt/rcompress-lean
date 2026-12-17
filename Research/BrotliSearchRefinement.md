# Preserve exact emitted bytes under any setup strategy

[SharedRefinement](../RCompress/Formats/Shared/Search/Share/SharedRefinement.lean) applies function equality at each shelf and lifts it through the list of context-selected dictionaries and base lengths. The selected ID, complete price and tie order therefore remain unchanged. Empty populations emit no pages regardless of strategy.

The equality is stronger than identical decoded output. It supports deterministic policy substitution when bitwise reproducibility matters. The experiment uses six generated targets per populated base length and two negative queries at every length.

[LYProofStudy](../Experiments/LYProofStudy.lean) records the checks in [LYProof](Data/LYProof.csv). Reproduce with `lake exe BrotliSharingStudy LYProof | cmp - Research/Data/LYProof.csv`.
