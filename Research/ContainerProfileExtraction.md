# Preserve extraction at every grant

[ConvertedArchive](../RCompress/Formats/Container/Profiles/ConvertedArchive.lean) factors extraction into profile-specific inspection and profile-independent content execution. The option equality covers both rejection and successful restoration of the complete archive. The negative theorem allows arbitrary changed credit and applies to all accepted archives. It is stronger than an assertion about a particular sample.

[NKExtractStudy](../Experiments/NKExtractStudy.lean) uses indexed and single-resource forms, compressed and raw storage, trailing padding, empty input and truncation in [NKExtract](Data/NKExtract.csv). No external Shared Brotli container implementation is assumed. The output claim is relative to the declared container interpretation and supplied dictionary and checksum policy. Reproduce with `lake exe ProfileConversionStudy NKExtract | cmp - Research/Data/NKExtract.csv`.
