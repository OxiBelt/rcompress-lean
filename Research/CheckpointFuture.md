# Recover visibility from future token outputs

[AllFutures](../RCompress/Algorithms/Checkpoint/AllFutures.lean) tests each positive distance through the policy window using any one admissible length. A successful copy exposes the selected historical byte first. An unavailable position rejects. This recovers both the values and effective length with no access to decoder internals. Conversely equal retained histories give identical reference feeds on all future traces.

[NFFutureStudy](../Experiments/NFFutureStudy.lean) uses eleven histories and five choices of the single allowed copy length in [NFFuture](Data/NFFuture.csv). The 42,955 distance probes include positions absent from one or both histories. Without a legal positive copy length the necessity proof is unavailable. Literal-only policies cannot in general recover old values. Reproduce with `lake exe CheckpointReplayStudy NFFuture | cmp - Research/Data/NFFuture.csv`.
