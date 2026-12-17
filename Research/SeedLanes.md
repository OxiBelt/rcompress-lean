# Schedule independent lanes from a partial snapshot

[BorrowedLanes](../RCompress/Algorithms/Seeds/BorrowedLanes.lean) maps a lane at absolute copy position i to back-distance d−(i mod d). This is between one and d for a positive d. Availability covers that whole interval. Selecting between the previous ring and current output is therefore sufficient even when the physical base would reject d.

[NELaneStudy](../Experiments/NELaneStudy.lean) gathers 29,171 logical lanes per width and compares the entire resulting tape against serial and split copying in [NELane](Data/NELane.csv). Zero-width scheduling follows the existing total fallback. The classes overlap. No assumption about the cost of a hardware gather, instruction set, alignment or boundary masking enters the proof. Reproduce with `lake exe SeedReplayStudy NELane | cmp - Research/Data/NELane.csv`.
