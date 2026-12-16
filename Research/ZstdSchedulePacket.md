# An incremental packet interface with one carried origin

[PacketPlans](../RCompress/Formats/Zstd/Templates/Schedule/PacketPlans.lean) calls the exact solver on the current batch with the actual prior origin. Return that batch's blocks and the exit origin. A client can consume the blocks, release local planning storage, and invoke the same operation on the next batch. The model assumes finality is supplied before emitting the final bit.

The only state needed across these packet calls is the optional origin, since this writer uses no match sequences. A packet is different from an independently framed stream. Write the frame header once. An empty batch is excluded so finality cannot disappear, but an empty block can represent empty source input.

[KQPacksStudy](../KQPacksStudy.lean) compares incremental calls, the recursive driver, the expected cost and actual decode in [KQPacks](Data/KQPacks.csv). Reproduce with `lake exe KQPacksStudy | cmp - Research/Data/KQPacks.csv`.
