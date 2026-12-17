# Locate the DEFLATE token-count threshold

[CompactTokens](../RCompress/Algorithms/Reservation/CompactTokens.lean) preserves both successful and failed token decodes under the compact transfer. For width zero the grouping convention uses one token. For positive b and effective window w, the saving is at most max(0, 258b − w) and can be positive only at the fully allocated horizon.

At 32 KiB the largest 127-copy batch is 32,766 bytes. A 128-copy batch can save 256 requests. At a 256-byte zlib window, one maximal copy can save two requests. These statements require a live transfer. A final group already avoids the entire history update. They also concern copy-heavy input. A group of literals can be much shorter.

[OCPacketStudy](../Experiments/OCPacketStudy.lean) checks the attainable bound on fully initialized rings at all eight window sizes in [OCPacket](Data/OCPacket.csv). Some grid entries coincide where a boundary equals a selected control. Reproduce with `lake exe CompactCodecStudy OCPacket | cmp - Research/Data/OCPacket.csv`.
