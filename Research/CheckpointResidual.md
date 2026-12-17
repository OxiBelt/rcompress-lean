# Preserve this output and a future suffix

[ResidualCut](../RCompress/Algorithms/Checkpoint/ResidualCut.lean) specifies the observation independently as scalar decoding followed by a chronological suffix of length at most r. If the block emits x, the suffix consists of the last max(0,r−|x|) old bytes followed by the final min(r,|x|) new bytes. When outputs match, cancellation removes that shared tail. Earlier copy-dependence theorems classify just the first component.

A single literal 0 on histories [23] and [24] emits identical output. At reach two the visible histories differ. Caching only touched bytes loses that distinction. A zero reach recovers output-only reuse. A reach at least as large as the available window needs careful handling of actually available length.

[NFResidualStudy](../Experiments/NFResidualStudy.lean) checks empty, one-token and two-token paths, with some insufficient replacement histories, across nine requested reaches in [NFResidual](Data/NFResidual.csv). The observation includes successful delivery. Matching two rejected inputs alone does not justify replacement of a successful block. Reproduce with `lake exe CheckpointKeysStudy NFResidual | cmp - Research/Data/NFResidual.csv`.
