# Recover raw and run-length writer output

[ScheduledPlain](../RCompress/Algorithms/Reservation/ScheduledPlain.lean) proves the negative result for any successful stream. If a lower allowance returned a different short answer, bounded acceptance would lift that answer to the larger allowance. Determinism forces both answers to be identical, contradicting the size gap.

Use actual decoded length to test shortage. Compressed byte length is irrelevant to this test. [NZPlainStudy](../Experiments/NZPlainStudy.lean) varies cycles and constant runs through 262,147 bytes, including a final partial block and the empty file payload in [NZPlain](Data/NZPlain.csv). Reproduce with `lake exe ScheduledZstdStudy NZPlain | cmp - Research/Data/NZPlain.csv`.
