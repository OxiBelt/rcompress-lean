# Replay concatenated repeat frames

## Restart the repeat state at every frame

[ChoiceVectors](../RCompress/Formats/Zstd/Reverse/ChoiceVectors.lean) lifts [single-frame correctness](ZstdChoiceFrames.md)
using the stream append theorem. This construction
permits different direct widths and repeated workloads.
Each item starts fresh and carries its own valid history.
A nonempty list may have empty decoded output.

The experiment uses full match depth for nine sources
at widths three, four and eight. Fifteen of the 37
selected frames use repeat offsets, with 28 such values
in total. [YWire](Data/YWire.csv) includes a slash-separated list of all
offset values in command order and the wire bytes.
The same frame may occur at several widths. The list
is a reproducibility corpus, not a sample of traffic.

## Cross-check

[YWireStudy](../YWireStudy.lean) decodes with both modeled window rules. The
Lean streaming replay checks three-byte chunks, including
the concatenation. The following additional check matched
all 38 files with Zstandard 1.5.7.

```sh
set -eu
lake exe YWireStudy .lake/repeat-joint-vectors | cmp - Research/Data/YWire.csv
for f in .lake/repeat-joint-vectors/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

For independent implementations, compare the exact
decoded bytes before drawing conclusions from encoded
lengths. Match the selected tag trace when diagnosing
differences in command pricing.
