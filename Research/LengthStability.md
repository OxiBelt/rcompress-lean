# Find a history that reproduces a packet

[PacketStability](../RCompress/Algorithms/Checkpoint/Variable/PacketStability.lean) chooses the empty history for unconditional rejection or for a missing source, the required amount of zero data for a reachable credit failure, and a recovered base for a successful branch. The minimal sparse extent survives normalization, and re-extracting the live values recovers the same key. The dense marker exposes an already clipped suffix.

[NGStableStudy](../Experiments/NGStableStudy.lean) checks complete packet equality and the observed witness lengths in [NGStable](Data/NGStable.csv). The witness is for the code's observation. It cannot restore unrelated original history. This distinction matters for a client that later requests a larger visible suffix. Reproduce with `lake exe VariableBytesStudy NGStable | cmp - Research/Data/NGStable.csv`.
