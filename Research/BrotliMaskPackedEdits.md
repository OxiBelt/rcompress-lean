# Full transform replay from packed ordinals

[MaskTransfers](../RCompress/Formats/Brotli/Snapshots/MaskTransfers.lean) combines rank recovery with the existing ownership and edit stages. Whole-word actions use the decoded flags. First-only actions use the leading unit directly. Identity and omission preserve their original semantics. The caller supplies the exact source at the selected row position. Supplying unrelated bytes of the same length violates this contract.

For repeated operations on one word, recover the mask once and reuse it while the source is live. The study records a separate one-decode-per-word charge. Its independent transform loop may perform multiple decodes. The 16,768 bytes of row fields and the reusable 2,976 bytes of weights exclude directory, payload and construction overhead. The results establish a storage option with measurable extra logical work.

[MJTrialsStudy](../Experiments/MJTrialsStudy.lean) compares 1,701,504 complete outputs in [MJTrials](Data/MJTrials.csv). Its five additional transforms use parameters 0, 1, 32,767, 32,768 and 65,535 and nonempty affixes on both sides. Reproduce with `lake exe MaskCostStudy MJTrials | cmp - Research/Data/MJTrials.csv`.
