# Coalesce the one-byte stress language

The [three-tile language](ContainerTileFamily.md)
uses single-byte pads to test decoder behavior.
For a writer, apply [RFC 9841 §8.4.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.1)
by grouping each positive gap into a single padding
chunk. [PaddingCoalesce](../RCompress/Formats/Container/PaddingCoalesce.lean) maintains a count of pending pad bytes.
A resource or the end flushes that count. No empty
gap becomes a chunk and the writer never emits
adjacent padding chunks.

## Properties

Expanding each group into its original tile bytes
recovers the symbolic history. Regrouping an already
normalized plan gives the identical plan. For any
alternative list of padding spans and resource tiles
with that expansion, `minimum` proves the writer
uses no more chunks. The proof tracks the extra
flush possibly owed by a nonzero pending count.

At emission the [exact padding writer](ContainerPaddingSize.md)
preserves the physical gap, including at all eight
shortest-field exceptions. `equivalent` composes
the [replacement law](ContainerPaddingReplacement.md)
through the unchanged resources, establishing
equal extraction for every suffix, policy, standard
table and output credit under full chunk admission.
The bounded hypothesis concerns the variable
extent. Byte strings and lists of chunks themselves
can differ.

A streaming implementation can accumulate one
pending length. It must know that length before
writing its varint, which may delay output. The
Lean proof of concept materializes the group list.
Body emission still costs the number of zero bytes.
For a smaller payload cap, first check the admission
condition or choose a cap-aware encoding.

## Checks

[PRunsStudy](../PRunsStudy.lean) enumerates all words through 14 variable
bytes and adds selected longer words. It independently
parses each new frame, compares the entire directory
value and tests a valid and two damaged endings under
both conventions. All 934 histories pass. The
16,386-byte all-padding case changes from 16,386
chunks to one. This single case explains much of
the aggregate reduction. The study makes no
throughput claim.

Replay [PRuns](Data/PRuns.csv) with `lake exe PRunsStudy | cmp - Research/Data/PRuns.csv`.
