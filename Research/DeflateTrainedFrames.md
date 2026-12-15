# Releasing trained dynamic blocks through gzip and zlib

Keep the opt-in compatible length relation isolated
from the regular format entries. The [two-book writer](DeflateTwoBooks.md)
uses the exact joint header optimizer and prefers ordinary
DEFLATE whenever compressed bytes tie. This experiment
sends its single final block through the two wrappers.

[DualGzip](../RCompress/Formats/Deflate/DualGzip.lean)
proves compatibility member and complete-file recovery,
preserving arbitrary valid optional fields and suffixes
at the member boundary. [DualZlib](../RCompress/Formats/Deflate/DualZlib.lean)
proves the same for a zlib stream with the 32 KiB
window writer, a level hint and optional preset.
The preset identifier binds the full supplied dictionary.
The compatibility readers from [the wrapper study](DeflateAliasWrappers.md)
check the original checksums and output credit.

[DualWrappers](../RCompress/Formats/Deflate/DualWrappers.lean)
accepts any source of tokens with the ordinary LZ validity
proof. Each member in a nonempty gzip list gets its own
empty history. A valid file with adequate aggregate
output credit recovers the flattened list of inputs.
[DualChange](../RCompress/Cost/DualChange.lean)
proves the exact change in wrapper bytes. With the same
metadata, preset, parse and adequate credit the ordinary
reader rejects the resulting stream exactly when the
writer saves a byte or more over its strict baseline.
Keep this search separate from an encoder required to
produce only strict output.

## Workloads and observed policy

[The vector table](Data/DFrame.csv) starts with the
60 histogram cases of the payload study. When the
ordinary parse would start with a match, prepend a
literal for empty history. Check each bare zlib stream,
gzip member and member inside a three-member file.
For the 54 inputs containing length 258 also reverse
the token list and send it with the five-byte preset
[4,5,6,7,8]. This puts a distance-one copy first.
The resulting content is the expansion of the reordered
parse. The independent reference is a fixed-code block
using the appropriate history.

For each class, ten encodings reduced the wire length
by a total of eleven bytes. Empty and nonempty
histories are separate comparisons. Tests check
truncation, suffix handling, aggregate credit, and
rejection without the required preset and with a
changed preset. None of this establishes strict
interoperability for the alternate form.

[All 234 external observations](Data/DFrameCLI.csv)
matched the expected outputs. GNU gzip checked the
60 gzip files, pigz checked those and 60 zlib streams,
and direct zlib decompression with the supplied preset
checked the other 54. Use the [reference tool protocol](DeflateAliasWrappers.md)
with the directory changed from dpermit to dframe.
Generate the vectors first.

```bash
set -eo pipefail
lake exe DFrameStudy .lake/dframe | cmp - Research/Data/DFrame.csv
```

Add `--quick` after the directory for the six routine
comparisons. Full generation repeats exact header
optimization in separate validation paths. Inherit
the same payload and header bounds as the two-book
study and add the ordinary metadata, checksum and
trailer costs. A future implementation can retain the
chosen header and the strict baseline price to avoid
that repeated work.
