# Emitting a selected archive point

## Contract

Run [validated collection](ZstdCollector.md) once and keep
the ordered pieces. Give each standard header a function
selecting the permitted forms. Skippable metadata consumes
no header option. Reuse [series selection](ZstdSeriesBills.md)
with its single common peak objective for serial processing.
The target may require either window rule or both rules.

[Assemble](../RCompress/Formats/Zstd/Assemble.lean) consumes
one selected header per standard frame and none for metadata.
The writer returns failure for missing or excess headers.
It copies the entire skippable wire at its original position.
For a standard frame it emits the new header followed by the
unchanged block and trailer range. The same frame syntax
witness works for every required rule. The proof uses the
original dictionary resolver and the original checksum facts.

[ArchiveFront](../RCompress/Formats/Zstd/ArchiveFront.lean)
adds the retained byte count to each header bill. Translation
by this constant preserves dominance. `bills` returns precisely
the efficient pairs of complete wire length and maximum
window over the declared header choices. `emit` selects
at a supplied peak cap, minimizing bytes and then window.
Every listed pair can be recovered at its own peak.
[ArchiveGate](../RCompress/Formats/Zstd/ArchiveGate.lean)
proves success iff an admissible bill fits, and proves
the original and rewritten byte streams decode to the
same output under the respective policies and original credit.

The scope fixes frame order and each body, trailer and metadata
payload. The byte saving is confined to header fields. The
maximum window models serial reuse. A decoder may have additional
storage requirements, especially for a single segment.
`render` constructs lists recursively. An indexed implementation
can instead alternate short header writes and references to
original byte ranges. The total length identity is directly
usable for allocation. Pricing an entire frontier is distinct
from the additional cost to materialize each chosen wire.

## Evidence

`lake exe ZAssembleStudy .lake/assembled` generates
[21 synthetic outputs](Data/ZAssemble.csv). The two-frame
mandatory example has windows 1024, 1025 and 1026 at lengths
43, 42 and 41 bytes. These are actual frames with a skippable
payload between them. Allowing omission of counts yields
39 bytes at 1024. A second file exhibits both optional-size
points. The 19-byte metadata-only series has zero output and
no standard header costs.

With the earlier fixtures, regenerate the [44 further
outputs](Data/ZAssembleCorpus.csv) from the five eleven-file
workloads, each interleaving eleven skippable frames.

```bash
export LC_ALL=C
.lake/build/bin/ZAssembleStudy .lake/assembled-corpus \
  .research-cache/corpus/*.bin
set -eo pipefail
for file in .lake/{assembled,assembled-corpus}/*.zst
do
  zstd -qdc < "$file" | cmp - "${file%-*}.bin"
done
```

All 65 selections, counting duplicates across policies, passed
both Lean replay rules and Zstandard CLI 1.5.7. Reopening the
written stream also verified all retained ranges in order.
For a positive frontier peak the test lowers the permitted
peak by one. The next result must be longer or infeasible.
On level 1 with disclosure preserved, one point has 687,322
bytes at peak 360,448. Another has 687,318 at 1,029,744.
Both belong to the same five-point frontier.
