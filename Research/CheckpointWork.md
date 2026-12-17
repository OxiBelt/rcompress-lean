# Bound first-fault survey inspections

[SurveyEnvelope](../RCompress/Algorithms/Checkpoint/SurveyEnvelope.lean) charges one inspection up to and including a possible first failure. Every earlier token emitted at least one byte. The scalar work model charges a dispatch per attempted token plus one replay unit per delivered byte of its successful prefix. It follows that twice the survey count exceeds scalar work by at most one.

[NFAdmitStudy](../Experiments/NFAdmitStudy.lean) distinguishes valid endings, a zero distance and an oversized copy after prefixes at five lengths in [NFAdmit](Data/NFAdmit.csv). The bound concerns the ordered check alone. Reconstructing an accepted block later costs additional work. Keep the check fused with an already required parsing or admission pass when practical. Reproduce with `lake exe CheckpointStateStudy NFAdmit | cmp - Research/Data/NFAdmit.csv`.
