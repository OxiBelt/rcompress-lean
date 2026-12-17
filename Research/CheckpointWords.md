# Number all keys of a given length

[CheckpointWord](../RCompress/Algorithms/Checkpoint/CheckpointWord.lean) packs the canonical address-order values into a little-endian integer. It uses two inverses. To prove a lower bound, scatter into the entire known history length so each constructed history lies in the original domain. To replay from storage, scatter into the shorter sufficient extent. The inverses agree on all designated values.

[NFWordStudy](../Experiments/NFWordStudy.lean) uses single-byte copies from the oldest available position and different future reaches. [NFWord](Data/NFWord.csv) counts all codes up through sixteen bits with 512 spread-out checks at each larger width. The arbitrary-precision natural is a mathematical rank. It does not prescribe conversion of large checkpoints to a single machine integer. Reproduce with `lake exe CheckpointStateStudy NFWord | cmp - Research/Data/NFWord.csv`.
