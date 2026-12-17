# Skip payload work on irreversible rejection

[PrunedDiagnostics](../RCompress/Formats/Container/Profiles/PrunedDiagnostics.lean) proves that the unchecked remainder from a blocked state cannot deliver a final result even if the entire payload suffix succeeds. The guarded product can return rejection at that transition. Induction covers failures of the payload handler itself, empty data, and arbitrary later frames of input.

[NKPruneStudy](../Experiments/NKPruneStudy.lean) uses a consumer that independently rejects a chosen size and compares the two schedules on duplicate footers, bad endings and valid layouts. [NKPrune](Data/NKPrune.csv) includes whole input, one-byte delivery and a header split. It establishes equality of pure results. It does not promise that the two handlers perform the same external actions before failure. Reproduce with `lake exe ProfileArchiveStudy NKPrune | cmp - Research/Data/NKPrune.csv`.
