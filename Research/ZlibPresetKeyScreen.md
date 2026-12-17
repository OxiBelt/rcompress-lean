# A reducer over accepted projections

[AcceptedKeys](../RCompress/Formats/Zlib/Preset/AcceptedKeys.lean) first checks the token-domain checksum and credit using the appropriate window. A candidate that fails has no key. Only after success does it gather the precomputed history addresses. A legitimate zero-length projection remains distinct from absence.

A shared address plan is prepared outside the per-candidate callback. Key equality is exact byte equality. The implementation does not assume a secondary hash is collision-free. The three-way reduction can stop as soon as it sees two distinct present projections.

[NDScreenStudy](../Experiments/NDScreenStudy.lean) includes empty traces, insufficient histories, duplicate entries and matched checksums. [NDScreen](Data/NDScreen.csv) records theoretical available key width separately from the number of distinct successful keys. Reproduce with `lake exe ProjectResultStudy NDScreen | cmp - Research/Data/NDScreen.csv`.
