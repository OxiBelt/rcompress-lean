# Staged output over a partial ring

[ReserveStage](../RCompress/Algorithms/Reservation/ReserveStage.lean) couples the existing tape with the controller that owns its base ring. Its accessible length is the prior used count plus the size of staged output. That sum can exceed the negotiated window. The proof establishes both directions of the distance decision only after applying the window constraint. Appending private output preserves the relation while leaving the controller unchanged.

[NWTapeStudy](../Experiments/NWTapeStudy.lean) independently inspects local and ring reads in [NWTape](Data/NWTape.csv). There are 16,544 local reads and 9,288 ring reads. An additional 1,666 requests exceed the available bytes. Do not merge the capacity and actual-distance checks. Reproduce with `lake exe ReservedPacketStudy NWTape | cmp - Research/Data/NWTape.csv`.
