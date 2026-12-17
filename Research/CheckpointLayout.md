# Share one layout between capture and reconstruction

[CompactRestore](../RCompress/Algorithms/Checkpoint/CompactRestore.lean) stores the minimal contiguous extent and a list of backwards offsets. Compute both once from the validated bill, length and reach. Capture reads from the original chronological array. Restoration works entirely from the positions and their values. A caller using the layout with other source lengths must re-establish sufficiency and residual shape first.

[NFResumeStudy](../Experiments/NFResumeStudy.lean) includes empty histories and zero credits in [NFResume](Data/NFResume.csv). The prototype represents every address explicitly, even the regular prefix. Retaining the prefix as a count is a compatible representation direction. The information count alone excludes this plan metadata and the temporary vector and array objects. Reproduce with `lake exe CheckpointStateStudy NFResume | cmp - Research/Data/NFResume.csv`.
