# Transpose 67,714 decision masks into four writes per field

[LocalMembership](../RCompress/Formats/Shared/Search/LocalMembership.lean) runs the online scanner once for a shift family. A fixed transform produces either the unrestricted or the reject mask by direct equality. The same set membership theorem applies to both cases.

Emit four codes for each field actually present. The reject key is never written. A collision between compatible fields is resolved later by their original rank.

[LWMaskStudy](../Experiments/LWMaskStudy.lean) records the checks in [LWMask](Data/LWMask.csv). Reproduce with `lake exe BrotliSearchStudy LWMask | cmp - Research/Data/LWMask.csv`.
