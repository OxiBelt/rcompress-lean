# Direct wire output from the refined solver

## Supply an answer, reuse the frame proof

[PrefixFrontiers](../RCompress/Formats/Zstd/Joint/PrefixFrontiers.lean) constructs a [frame provider](ZstdPhysicalBlock.md)
from each correlated solver. The physical objective remains
unchanged. The [admission and frame theorems](ZstdFrameSearch.md)
then apply to these concrete outputs, including exact byte
length, issue replay and both sides of the decoder credit
test. Equal correlated methods produce equal action lists.

[ZLinkFrameStudy](../ZLinkFrameStudy.lean) checks twenty frames over seven inputs at widths
four and eight. On the 39-byte threshold example, width
four has the 47-byte, ten-issue result. At width eight,
a raw 48-byte, five-issue frame competes with the 47-byte,
six-issue compressed frame. On the 80-byte control at
width eight, the two choices take 29 and 33 bytes at
eleven and ten issues respectively. Reproduce [ZLinkFrame](Data/ZLinkFrame.csv)
with `lake exe ZLinkFrameStudy | cmp - Research/Data/ZLinkFrame.csv`.

All twenty files also matched Zstandard CLI 1.5.7. After
regenerating the files, check them with

```sh
set -eo pipefail
for f in .lake/zstd-prefix-shapes/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

The generated vectors include the exact bytes for independent
implementers. They cover one subset of the standard and
do not estimate hardware performance.
