# Exact threshold bytes and packet replay

[ActualFiles](../RCompress/Formats/Brotli/Reference/ActualFiles.lean) fixes the decimal stream octets. [LVRealStudy](../LVRealStudy.lean) regenerates each dictionary, expected output and compressed wire into the build directory and records lengths and octets in [LVReal](Data/LVReal.csv). Reproduce with a full build followed by these commands.

```bash
set -eo pipefail
.lake/build/bin/LVRealStudy .lake/required | cmp - Research/Data/LVReal.csv
for name in earlier alias unique
do
  f=".lake/required/$name"
  .lake/build/bin/Pipe br-shared 1 4 serialized "$f.dict" < "$f.br" | cmp - "$f.bin"
  .lake/build/bin/Pipe br-shared 2 4 staged 1 24 serialized "$f.dict" < "$f.br" | cmp - "$f.bin"
done
sha256sum .lake/required/*.dict
```

| Dictionary | SHA-256 |
|---|---|
| alias.dict and earlier.dict | `96f409f8569e8fdb3e19f407536b1aa992eed913657cc400569dc1cec2551fd1` |
| unique.dict | `ae5a7e9c5aab1d7bc72fcd76367d05c67414ce0a6ba16a83a9fb7685b86a69f6` |

The first dictionary gives a 14-byte late stream and a 12-byte ordinary alias for four copies of 65. The second dictionary forces the wide copy for three copies of 65. These are Lean readback and packet checks for serialized Shared Brotli. The ordinary CLI cross-check does not cover this dictionary format.
