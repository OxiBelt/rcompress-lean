# Convert the flag without joining packets

[FlagStream](../RCompress/Formats/Container/Profiles/FlagStream.lean) uses a countdown including the byte to edit. At zero the untouched list of remaining packet references passes through. With an empty packet the remaining count is unchanged. The packet law follows from a more general concatenation identity for every starting count.

[NKPacketStudy](../Experiments/NKPacketStudy.lean) varies short and complete inputs and every ordered pair of cuts, adding empty packets deliberately. [NKPacket](Data/NKPacket.csv) includes repeated cuts at both ends. Some short inputs are syntactically invalid. The edit is defined even there and preserves the corresponding refusal. Reproduce with `lake exe ProfileConversionStudy NKPacket | cmp - Research/Data/NKPacket.csv`.
