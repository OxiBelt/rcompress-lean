# Emit frames after shared table preparation

## Preserve representatives as well as prices

Run the [history-independent interior](ZstdDeferredPlanner.md)
once, close the recorded candidates at a specified
start and apply byte projection and witness extraction.
[DeferredWire](../RCompress/Formats/Zstd/Reverse/DeferredWire.lean) proves that the token lists are identical to the
[deterministic planner](ZstdDeferredRecovery.md).
The resulting block choices agree in the same order.
This equality refers to the same search strategy.
Other solvers with equal prices can make different
choices on tied alternatives.

## Reproduction

[UDispatchStudy](../UDispatchStudy.lean) uses a depth of three, allowance twelve,
three widths and eight sources. The 31 frames comprise
ten raw, three run and eighteen compressed cases.
Together they occupy 543 bytes and decode to 354.
The single and concatenated vectors in [UDispatch](Data/UDispatch.csv) all pass
both profile checks and Zstandard 1.5.7.

```sh
set -eu
lake exe UDispatchStudy .lake/zstd-deferred-vectors | cmp - Research/Data/UDispatch.csv
for f in .lake/zstd-deferred-vectors/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```

CI repeats the stream check with seven-byte chunks.
Reuse avoids repeated interior evaluation for different
initial histories. It does not bound the number of
intermediate labels at a crowded row.
