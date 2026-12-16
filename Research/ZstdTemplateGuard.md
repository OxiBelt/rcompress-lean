# Optional preflight on resident literal data

[ByteGate](../RCompress/Formats/Zstd/Templates/ByteGate.lean) dispatches on the exact book identity. For an unsupported book call the ordinary path once. For supported books first test the extent and required positions. Decode only after success. The single-stream path uses independent expansion, and the four-stream path uses the predicted slicing reader.

A guard may duplicate some work on legal streams. Its purpose is to let a caller choose when to reserve output or begin speculative processing. Treat it as optional for resident arrays. A packet reader cannot inspect the final marker until that byte is available.

[KPGuardStudy](../KPGuardStudy.lean) exercises successful, shortened and changed-marker inputs in [KPGuard](Data/KPGuard.csv). Reproduce with `lake exe KPGuardStudy | cmp - Research/Data/KPGuard.csv`.
