# Only a complete terminal byte can change

[FermentLane](../RCompress/Formats/Brotli/Segmentation/FermentLane.lean) performs ASCII uppercasing at a complete one-byte unit, XOR with 32 on the second byte of a complete two-byte group and XOR with 5 on the third byte of a complete three-byte group. An inactive or earlier position returns its input.

The rule includes unusual follower bit patterns. A terminal byte can itself resemble a new leader. A correct mask must still classify it by the original group.

[MEFermentStudy](../Experiments/MEFermentStudy.lean) records the checks in [MEFerment](Data/MEFerment.csv). Reproduce with `lake exe BrotliFragmentsStudy MEFerment | cmp - Research/Data/MEFerment.csv`.
