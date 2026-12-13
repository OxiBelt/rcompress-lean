# DEFLATE as a bounded bit machine

The [replay engine](RollingHistory.md) accepts LZ tokens, and the
[refill machine](Refills.md) consumes bounded positive-length bit
transitions. This layer translates every DEFLATE block form into
those transitions and connects the two independent specifications.

## States and transition limits

| Stage | Consumption | Effect |
|---|---:|---|
| Fixed opening | 3 bits | Install the fixed tables |
| Stored opening | 35 to 42 bits | Read flags, skip arbitrary alignment, check length and inverse |
| Stored payload | 8 bits | Emit a literal, decrement count or finish the block |
| Dynamic opening | 17 bits | Read flags and keep the first 14 bits of metadata |
| Dynamic field group | 12 to 57 bits | Finish the 4 through 19 three-bit fields and verify metadata |
| Width command | 1 to 14 bits | Grow the joint literal and distance width vector |
| Fixed item | 1 to 31 bits | Emit a token or finish the block |
| Dynamic item | 1 to 48 bits | Emit a token or finish the block |
| Terminal | No outgoing edge | Return unused bytes |

[Entry](../RCompress/Formats/Deflate/Entry.lean) and
[FieldsStage](../RCompress/Formats/Deflate/FieldsStage.lean) split
the dynamic metadata at a fixed point. The second stage reuses the
previous metadata reader on the saved 14 bits and current input.
The maximum consumption charged to the new reservoir is 57 bits.
The saved count prefix and any temporary list used for reconstruction
are separate from the numeric reservoir. [Growth](../RCompress/Formats/Deflate/Growth.lean)
stores the running width vector reversed to obtain the previous
width from its head and append a run with work proportional to the
new entries. The previous width survives the alphabet boundary.
Build the command alphabet once when entering this phase. Keep the
number of unfilled slots as a separate counter.

[Modes](../RCompress/Formats/Deflate/Modes.lean) relates each
executable transition to a single-step specification. The
[control state](../RCompress/Formats/Deflate/Control.lean) advances
the bit phase modulo eight. A zero-length stored block leaves the
payload state immediately. The terminal flag is carried to the end
of the current block. No alignment is inserted between two compressed
blocks. The stored opening computes alignment relative to all preceding
bits. The [state invariant](../RCompress/Cost/LiveBounds.lean)
bounds stored counters, the metadata fields, the total of accumulated
and outstanding widths, individual width values and the sizes of
installed data tables. The retained numeric prefix is at most
56 bits, allowing at least one more byte. Its capacity is 64 bits.

## Equivalence

[BodyPath](../RCompress/Formats/Deflate/BodyPath.lean) separates each
stored or Huffman body from its continuation. [WidthPath](../RCompress/Formats/Deflate/WidthPath.lean)
and [TreePath](../RCompress/Formats/Deflate/TreePath.lean) prove in
both directions that commands produce exactly the book described by
the independent header relation. [UnitBlock](../RCompress/Formats/Deflate/UnitBlock.lean)
and [BlockPath](../RCompress/Formats/Deflate/BlockPath.lean) join and
split the opening, body and next state. [WirePath](../RCompress/Formats/Deflate/WirePath.lean)
proves the full stream language equivalent to a machine trace followed
by the independent history expansion relation.

[LiveRead](../RCompress/Formats/Deflate/LiveRead.lean) gives equality
to the earlier whole-stream reader on all inputs. It covers both tree
policies, every supplied history, window and output limit, every
refill cap and each correct replay engine. Successful cases return
identical bytes and an identical unread suffix. Failure in either
syntax or replay is mapped to the same absent result as the reference.
The strict raw interface rejects trailing bytes. This two-stage
executable still materializes the token list for the input span and
may finish syntax processing before discovering insufficient output
credit. Bounded cursors do not bound those list or output allocations.

## A tight header bound and an interoperability difference

For the code-length alphabet a direct symbol costs at most seven
bits. A repeat can consume up to fourteen but expands to at least
three widths. Therefore each command costs at most seven bits
per expanded width. Add at most 14 + 3 × 19 metadata bits.
[HeaderCeiling](../RCompress/Cost/HeaderCeiling.lean) proves, for
L literal/length entries and D distance entries,

```text
header bits ≤ 71 + 7(L+D) ≤ 2,297
D ≤ 30 implies header bits ≤ 2,283.
```

Neither price includes the three block-opening bits. The proof
covers every legal header, including arbitrary repetitions. It
sharpens the conservative 4,523-bit fuel bound from the [refitting
study](HeaderRefit.md). [LargeHeader](../RCompress/Experiments/LargeHeader.lean)
attains **both** maxima. Transmit all nineteen metadata fields.
Give direct commands 0 and 1 width seven and fill the remaining
capacity with six leaves of lengths 1 through 6. Use a pair of
one-bit leaves in each data tree. Write every width separately,
including the zero suffix. The end code alone terminates the body.
No distance is emitted.

[RFC 1951 §§3.2.6–3.2.7 and 3.3](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.7)
distinguish the transmitted distance count from actual use of reserved
codes. This model permits 32 transmitted lengths and forbids decoding
distance symbols 30 and 31. In the longer test both corresponding
widths are zero. GNU gzip 1.14 and pigz 2.8 reject this stream and
accept the shorter control. The pigz diagnostic reports too many
length or distance symbols. Both streams decode in Lean with an
output limit of zero. This comparison does not attribute an internal
mechanism to the other tools. Keep the full reader range and the
existing trained writer's at-most-30 distance alphabet.

| Declared distances | Raw bytes | SHA-256 of raw bytes |
|---:|---:|---|
| 30 | 286 | `330634ce6c9d6eaf4ae09f8b7abcff34e14f77c0f39fed8f38575a6cca6e75eb` |
| 32 | 288 | `309089e306179478f425ff7fcf83f2af8b11c21cb2e0e99a13837c98192a345f` |

## Reproduction and handoff

Build with `lake build` and run `lake test`.
[Checks](../Checks/Live.lean) include every split of both extremal
headers, the crossing repeat, mixed blocks, credit and history edges,
65,535-byte stored boundaries and 2,496 comparisons under single-bit
changes. Use the [corpus protocol](Corpus.md) and the
[partition study](BlockCuts.md) to prepare the raw inputs.

```bash
set -euo pipefail
cd .research-cache
v=../.lake/build/bin/Vectors
for f in corpus/*.bin; do
  for level in 1 6 9; do
    for cap in 1 8; do
      "$v" inflate-live "$cap" 1100000 < "$f.$level.raw" | cmp - "$f"
    done
  done
  "$v" inflate-live 8 1100000 < "$f.strict.blocks" | cmp - "$f"
done
gzip -nc </dev/null > empty-envelope.gz
for n in 30 32; do
  "$v" large-header "$n" </dev/null > "large-$n.raw"
  "$v" inflate-live 8 0 < "large-$n.raw" | cmp - /dev/null
  sha256sum "large-$n.raw"
  { head -c 10 empty-envelope.gz; cat "large-$n.raw"; tail -c 8 empty-envelope.gz; } > "large-$n.gz"
  for tool in gzip pigz; do
    if "$tool" -dc < "large-$n.gz" | cmp - /dev/null; then
      echo "$n $tool accepted"
    else
      echo "$n $tool rejected"
    fi
  done
done
```

All 77 corpus comparisons passed. In a future implementation keep
the count prefix available across refills, preserve the bit phase
through every item and leave the final unused high bits unconstrained.
A negative result from a partial reader must be interpreted using
the current bound. Fields that have crossed that bound without a
valid transition cannot become valid with further input. Never
publish the final wrapper result before verifying its integrity
fields.
