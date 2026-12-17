# Preserve residual credit as well as the boundary

[StreamOutcome](../RCompress/Algorithms/Checkpoint/StreamOutcome.lean) keeps the original reference feed and trims its returned chronological history after a successful execution. Residual credit depends on the grant and delivered bytes. Therefore the paired observation already contains the variable information needed for the whole restricted state. The same implication rejects a failed substitute of a successful source.

[NFObservationStudy](../Experiments/NFObservationStudy.lean) directly compares successful records including remaining credit in [NFObservation](Data/NFObservation.csv). A caller asking for a shorter visible suffix must also limit what future consumers can read. Use the entire window for unrestricted continuation in the same stream. Reproduce with `lake exe CheckpointStateStudy NFObservation | cmp - Research/Data/NFObservation.csv`.
