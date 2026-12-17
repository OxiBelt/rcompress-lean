# Omit every unnecessary tag

[PacketShape](../RCompress/Algorithms/Checkpoint/Variable/PacketShape.lean) makes the flag decision from parameters alone. A credit-only distinction needs a flag if the threshold is positive. Successful regimes need one if either the seed or clipped residual is positive. The body size comes from the sparse address count or the dense clipped request.

[NGPacketBitsStudy](../Experiments/NGPacketBitsStudy.lean) checks the exact width without constructing a geometric integer for each body. [NGPacketBits](Data/NGPacketBits.csv) accounts separately for 136,950 payload bytes and the tag count. A flat array of structures can waste the sub-byte saving. A future implementation can pack flags separately provided it preserves the same metadata alignment. Reproduce with `lake exe VariableBytesStudy NGPacketBits | cmp - Research/Data/NGPacketBits.csv`.
