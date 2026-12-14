# Retargeting an intact standard frame

## Interface

The input is exactly one standard Zstandard frame. Its dictionary
resolver, registration checks and checksum mode are fixed. The
target goal supplies a maximum declared window and optionally
one boundary rule. Leaving the rule unspecified requires acceptance
by **both** readings on the same parsed dictionary. The
[RFC 9659](https://www.rfc-editor.org/rfc/rfc9659#section-3)
window gate is obtained with `httpMax`. A different source policy
can admit a larger original declaration.

1. [FrameCut](../RCompress/Formats/Zstd/FrameCut.lean) parses
   a header, nonempty block stream and trailer with exact end.
   Retain the actual byte suffix following the header.
2. Resolve the dictionary. [TargetMode](../RCompress/Formats/Zstd/TargetMode.lean)
   calls [projection](ZstdProjection.md) and builds a request for
   the selected rule or the larger floor when both are required.
3. [MoveFrame](../RCompress/Formats/Zstd/MoveFrame.lean) exposes
   `trusted` for previously validated material and `checked`
   for arbitrary input. The checked plan validates the entire
   source with the ring decoder before projecting it.
   `verified` proves existence of a checked plan iff the input
   is a standard frame with an accepted output within budget.
4. Call `Plan.headers` with the permitted [header forms](ZstdHeaderMenu.md).
   An empty list is a valid source with an infeasible target.
   The chosen policy can require unchanged disclosure, a known
   count, a contiguous segment, or any subset. Use `noSegment`
   to exclude a contiguous allocation obligation.
5. `Plan.emit` prepends the chosen bytes to the retained suffix.
   The source and target share all block headers, compressed
   contents and any checksum bytes. No entropy recoding or
   checksum rewrite is needed. A caller with an immutable input
   buffer can emit a new prefix and an unchanged input range.

## Proof and cost

[FrameAdmission](../RCompress/Formats/Zstd/FrameAdmission.lean)
proves the request inequality necessary and sufficient for
the original block stream, trailer, output and target policy,
under the source validity premise and chosen form.
[FramePareto](../RCompress/Formats/Zstd/FramePareto.lean)
proves exact frontier membership among legal replacements
with the unused bit cleared. `Records.output` gives the
resulting stream relation for every selected header and
required rule. The frame length changes by exactly the
header length difference. Those lengths include magic bytes.

The semantic claim concerns the supplied dictionary object.
Dictionary lookup policy and parsed tracks are held fixed.
A client changing the dictionary interpretation must first
validate that object in its new environment. The new bytes
are suitable only under the chosen content-size and segment
policy. Never use success of the trusted pass to validate a
source. The checked reference materializes input, parsed blocks
and full output, then reads the sequence sections again in the
projection. It is a correctness baseline for fusion.

## Reproduction

`lake exe ZMoveStudy .lake/retarget` emits the
[synthetic results](Data/ZMove.csv). The 21 outputs cover empty
raw, empty RLE, repeated data, long references and different
header policies. A 26-byte checksummed frame requested 32 GiB
and emitted just 67 bytes. It becomes 14 bytes with a declared
window of 67. The original is rejected at the HTTP cap.
A cap of 66 accepts no replacement even when all forms are
allowed. Truncation, trailing data, wrong checksum, missing
Huffman book and short output credit exercise rejection.

With the [corpus and dictionaries](ZstdProjection.md), run
in a C-locale shell.

```bash
.lake/build/bin/ZMoveStudy .lake/move-corpus \
  .research-cache/corpus/*.bin .research-cache/corpus/fixture.dict
set -eo pipefail
for file in .lake/{retarget,move-corpus}/*.zst
do
  base=${file%-*}
  if test -f "$base.dict"
  then zstd -qdc -D "$base.dict" < "$file" | cmp - "$base.bin"
  else zstd -qdc < "$file" | cmp - "$base.bin"
  fi
done
```

There are [238 further outputs](Data/ZMoveCorpus.csv) including
a trained ID 42839 and an implicit raw dictionary. All 259
decoded externally using Zstandard CLI 1.5.7. Lean independently
checked both rules, exact suffix equality and unchanged outputs.
Each policy and frontier point is a separate sample. Duplicate
wires across policies are intentional. These are vector
cross-checks, without native timing.
