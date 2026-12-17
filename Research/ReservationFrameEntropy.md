# Recover grouped entropy writer output

[ScheduledEntropy](../RCompress/Algorithms/Reservation/ScheduledEntropy.lean) combines the wire-level refinement with the engine's independent writer theorem. The universal statement is conditional on the certified engine interface. It does not assert that every available parser produces the smallest representation. Neither sender nor receiver needs to communicate the reservation policy.

[NZFSEStudy](../Experiments/NZFSEStudy.lean) pairs a bounded greedy source with the two engine settings, four block limits and ten lengths in [NZFSE](Data/NZFSE.csv). The mixture of raw, run-length and compressed blocks tests that block selection and physical history management remain separate. Reproduce with `lake exe ScheduledZstdStudy NZFSE | cmp - Research/Data/NZFSE.csv`.
