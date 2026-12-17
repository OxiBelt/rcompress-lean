# Read compressed and plain blocks with spare capacity

[ScheduledPart](../RCompress/Algorithms/Reservation/ScheduledPart.lean) supplies the split replay theorem with a tape that may have more allocated cells than valid bytes. The proof separates raw and run-length payloads from the compressed case. It transports literal pool parsing, sequence parsing, repeat state and final literal append through the equality. Unused cells never become candidate history.

The decoder still materializes block output, entropy tables and the literal pool. The extra hypotheses constrain only retained output. [NZPartStudy](../Experiments/NZPartStudy.lean) compares option-valued bytes on plain, compressed, incomplete and reserved inputs in [NZPart](Data/NZPart.csv). Full track agreement follows from the theorem. Reproduce with `lake exe ScheduledFrameStudy NZPart | cmp - Research/Data/NZPart.csv`.
