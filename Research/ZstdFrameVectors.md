# Concatenation and independent frame vectors

## Frame series

[FrameVectors](../RCompress/Formats/Zstd/Joint/FrameVectors.lean) composes the frame grammar and the independent joined
output relation. Every nonempty batch of [verified actions](ZstdFrameSearch.md)
from possibly different requests and widths yields the
concatenation of the input bytes. The wire length is at most
the total source length plus nine bytes per entry. Concatenation
creates separate frames with fresh state each time.

## Reproduce the file-level checks

[ZVectorsStudy](../ZVectorsStudy.lean) saves eight raw, two run-length and sixteen compressed
one-block frames, then one combined stream of 610 bytes with
684 bytes of output. [ZVectors](Data/ZVectors.csv) records complete hexadecimal wire
images, including the combined vector. Run `lake exe ZVectorsStudy | cmp - Research/Data/ZVectors.csv` for the
default directory. To cross-check with a non-Rust reference
from the repository root, use the following vector-only loop.

```sh
set -eo pipefail
lake exe ZVectorsStudy .lake/joint-zstd-vectors | cmp - Research/Data/ZVectors.csv
for f in .lake/joint-zstd-vectors/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

All 27 files matched Zstandard CLI 1.5.7 locally. The
repository checks additionally pipe each file through the
Lean reader in both window modes with a 4,096-byte output
limit and input chunks of one and nine bytes respectively.
The external tool supplies interoperability evidence only.
The correctness argument is independent of that tool.
