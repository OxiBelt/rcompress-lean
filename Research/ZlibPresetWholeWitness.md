# A separating raw probe survives wrapper integrity checks

[ObservedBody](../RCompress/Formats/Zlib/Preset/ObservedBody.lean) reasons about agreement on a specific result. If the alternative decoder returned the same result, it would have the same output trailer and hence the same raw field by cancellation. This would contradict the raw probe. A different result or a rejection is enough to distinguish. It is unnecessary to assume any checksum is collision-free.

Choose either side having a byte at the first different position. Attach its identifier, the appropriate raw probe and the checksum of its actual three-byte output. The file body has at most 13 bytes, plus the already known two-byte header.

[NAProbeStudy](../Experiments/NAProbeStudy.lean) emits probes for equal-ID histories with a shared suffix and records complete wire octets in [NAProbe](Data/NAProbe.csv). In these examples the second output checksum does not validate. A separate study demonstrates both results can also succeed. Reproduce with `lake exe PresetEquivalenceStudy NAProbe | cmp - Research/Data/NAProbe.csv`.
