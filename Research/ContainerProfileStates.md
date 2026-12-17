# Six states for an immediate-output converter

[FlagStateMinimum](../RCompress/Formats/Container/Profiles/FlagStateMinimum.lean) allows an arbitrary saved index after each input prefix and a decoder that receives only this index and the future bytes. It must emit the suffix of the complete transformed stream following the already delivered prefix. Six prefixes of zero through five zeros produce six different responses to a common five-byte suffix. The injection argument proves the lower bound. The countdown realizes it.

[NKStateMinStudy](../Experiments/NKStateMinStudy.lean) checks all prefix lengths through ten against six suffixes in [NKStateMin](Data/NKStateMin.csv). The complete theorem ranges over arbitrary byte lists. The bound changes if the transport itself exposes an offset, buffers earlier output, or accepts only inputs with additional structure. Reproduce with `lake exe ProfileConversionStudy NKStateMin | cmp - Research/Data/NKStateMin.csv`.
