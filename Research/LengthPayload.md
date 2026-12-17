# Choose the sparse key or the marked suffix

[DirectPacket](../RCompress/Algorithms/Checkpoint/Variable/DirectPacket.lean) uses a flagged zero body for an insufficient prior. When the residual fits in the seed, capture just the specified positions on the canonical length-s base and restore them by scatter. Otherwise store the clipped suffix with its delimiter. Reusing the wrong regime can erase a read or a distinction between absence and zero.

[NGPacketStudy](../Experiments/NGPacketStudy.lean) compares the restored history against the independent paired observation in [NGPacket](Data/NGPacket.csv). On the sparse path a zero-filled reconstruction buffer may cost more memory than the saved values. The implementation handoff must budget this extent even if a later engine represents it virtually. Reproduce with `lake exe VariableBytesStudy NGPacket | cmp - Research/Data/NGPacket.csv`.
