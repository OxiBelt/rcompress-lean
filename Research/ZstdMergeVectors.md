# Verify deterministic frame sequences

## A compositional boundary

[MergeVectors](../RCompress/Formats/Zstd/Reverse/MergeVectors.lean) relates lists of independently priced frames to
concatenated content. Each frame starts with its own
initial repeat state. The proof composes stream
relations, including empty decoded frames, and derives
rejection below the aggregate output length by
determinism.

[UWireStudy](../UWireStudy.lean) runs three widths on eight sources, including
the [ten-byte separation](ZstdTenBytes.md), a
[tie-preserving repricing failure](ZstdOffsetTradeWitness.md)
and the [ambiguous offset trace](ZstdMergeAmbiguity.md).
The output includes ten raw, three run and nineteen
compressed frame cases. There are 24 repeat values
in aggregate. All 32 cases and the concatenation pass
both profile checks and the independent decoder.

## Reproduction

The hex ledger [UWire](Data/UWire.csv) records values in command order.
To cross-check with Zstandard 1.5.7 use

```sh
set -eu
lake exe UWireStudy .lake/zstd-normal-vectors | cmp - Research/Data/UWire.csv
for f in .lake/zstd-normal-vectors/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

The streaming check in CI also feeds three-byte chunks.
Different efficient plans can share wire bytes.
This collection checks interoperability on the reported
examples and carries no native performance claim.
