# Separate end-of-block syntax from accepted fill

[GrowthProgress](../RCompress/Algorithms/Reservation/GrowthProgress.lean) proves the counterexample on the byte `ff`. Four leading one bits encode an ordinary 24-bit window. Two more encode the last empty meta-block. The remaining two are both one. The reader therefore reaches terminal syntax while the complete stream is invalid, for either extension mode and every output allowance.

Test the suffix even if the last output batch is empty. [OAGuardStudy](../Experiments/OAGuardStudy.lean) probes each possible first byte with no further bytes, an extra zero or an extra `ff` at zero output credit, under all strategies and both modes in [OAGuard](Data/OAGuard.csv). A final success requires the caller to have supplied the full stream. Reproduce with `lake exe GrowingStreamStudy OAGuard | cmp - Research/Data/OAGuard.csv`.
