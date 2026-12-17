# Certify four comparable checkpoint strategies

[ComparableSnapshots](../RCompress/Algorithms/Checkpoint/ComparableSnapshots.lean) keeps a full chronological window or its shortest adequate suffix for the contiguous candidates. The two sparse candidates collect and scatter the exact key. One constructs every touched address before filtering out those already retained. The other shifts the origin, tightens the distance and bypasses discovery where possible. Both use the same sorted address convention.

[NFChoiceStudy](../Experiments/NFChoiceStudy.lean) covers literal, local and far references and two-copy traces in [NFChoice](Data/NFChoice.csv). A context with a larger future reach could distinguish some of these substitutes. The chosen reach is part of the API contract. Reusing a result in a more demanding context needs a separate certificate. Reproduce with `lake exe CheckpointReplayStudy NFChoice | cmp - Research/Data/NFChoice.csv`.
