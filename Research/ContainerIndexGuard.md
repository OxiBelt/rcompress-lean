# Rejecting from only a prefix of the directory

## Integration

[EntryRegion](../RCompress/Formats/Container/EntryRegion.lean)
reads the outer varint, checks that the declared body fits
and clips the interval to that body. Require type nine
and read the repeat-metadata pointer. A truncated pointer
cannot borrow bytes from a following chunk.
[RegionDirectory](../RCompress/Formats/Container/RegionDirectory.lean)
proves that, at every nonzero pointer, this process followed
by a sequence of entries has exactly the same grammar as a
directory returned by the [ordinary seek](ContainerDirectoryJump.md).

[DirectoryCut](../RCompress/Algorithms/DirectoryCut.lean)
replaces the sequence and complete row lists by the
[incremental credit scan](ContainerDebit.md). It preserves
the entire result of the local budget check, including
its failure behavior on invalid directories. Zero pointers
still indicate absence and do not trigger a scan.

[IndexedGuard](../RCompress/Algorithms/IndexedGuard.lean)
lifts this to the two footer modes. `filter_eq` gives the
same decision as the [materializing guard](ContainerGuard.md).
`equal` proves that `guardedAt` returns exactly the ordinary
extraction result on **all** inputs for any sample width,
decoder environment, dictionary choices, footer convention
and output credit. Always perform the normal checks before
returning an archive. If the trailing-padding profile is
enabled the guard is bypassed.

## Costs and evidence

The caller already has the input array. The guard reads
at most a flags byte, 28 suffix bytes, nine length bytes,
one type byte and nine repeat-pointer bytes before reaching
the entries. Each subsequent request group takes at most
617 bytes regardless of the claimed copy length. The
entry cursor does not construct a complete directory list.
[GuardEffect](../RCompress/Cost/GuardEffect.lean)
ties the attempt count to the first excess position and
bounds it by ⌊(file size + 4)/5⌋ even on malformed input.
This accounting excludes repeated bytes in caller caches
and all work on the full extraction path. When budgets are
usually sufficient, a standalone precheck needs justification.

Run `lake exe CCutStudy --oracle`. [33,480 comparisons](Data/CCut.txt)
include bad copied headers, absent directories, mutations
and prefixes, flags and both local footer modes. The guard
refused 24,970 before extraction. Test dimensions include
multiple widths and credits, so this is not a count of
distinct files.

`lake exe CCutStudy` uses real complete archives with one
8,192-byte resource and otherwise empty data. For 1,024
resources at 8,191 bytes of credit, placing that resource
first, at position 512 or last gives 1, 513 or 1,024
entry attempts respectively. At 8,192 all entries and
the full decoder are required. [The sizes](Data/CCut.csv)
change slightly with resource order because the absolute
offsets use varying numbers of bytes.
