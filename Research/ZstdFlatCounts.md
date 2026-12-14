# Flat directories and executable book keys

The [variable width model](ZstdNarrowCounts.md) proposed three
bytes per band. This layer stores them as bytes, with no
per-band runtime pointers in the final result.

## Layout

[ByteDirectory](../RCompress/Core/ByteDirectory.lean)
concatenates the rounded payloads and separately emits their
directory. For each band write a little-endian 16-bit byte
start relative to the payload array and one unsigned stride
byte. Empty bands use the current start and width zero.
The builder checks the overall byte range and the strides
before exposing either buffer.

[BandDirectory](../RCompress/Prefix/BandDirectory.lean) proves
the first directory index for level j is
`2^(j+1) − 2 − j` through j=7. Add x−2 for child x.
For the nontrivial stored levels, extract the three-byte
item at three times this index. The budget position i is
the current budget minus the [band lower endpoint](ZstdCountSlices.md).
Extract the field of width w at bit offset
`8 × start + i × w`. For x≤1 or the final two levels keep
the existing arithmetic answers.
[FlatCounts](../RCompress/Prefix/FlatCounts.lean) proves equality
on all reachable prices and the exact array-length cost model.
Recovery handles every alignment and does not require extra
bytes at the end.

[BookKeys](../RCompress/Prefix/BookKeys.lean) connects the
two flat tables to the literal verifier. A legal key round trip
returns the exact same boundary engine. Prepare the array pair
once per family and supply both the right family and key width.
Use 254, 36 and 43,439,245,624 for all books. Use 127, 32 and
3,105,072,736 for directly representable books. The proof
requires a successfully built table. Keys at or above the
family cardinality are rejected. The two byte arrays are
trusted internal structures, with no external table parser
or corruption checking here.

## Evidence

Run `lake exe ZFlatStudy`. Both [flattened tables](Data/ZFlat.csv)
match the 1,122 directory bytes and 55,928 or 19,887 payload
bytes in the earlier cost model. The harness checks every
nontrivial price in the reachable interval model, 1,032
ordinals per family and 24 wire representatives per family
against the actual parser on every bit string up to length
eleven. The total for the last comparison is 196,560 queries.

Using the [Zstandard fixtures](ZstdProjection.md) under a
C-locale shell, run
`.lake/build/bin/ZFlatStudy .research-cache/corpus/*.bin`.
For the [124 fresh books](Data/ZFlatCorpus.csv), 60 have
at most 129 slots. Their weights could have been written with
direct nibbles, even though every source used an FSE weight
description. Check each book against every short bit string
using the full key, and again with the smaller key when
eligible. The nine reused sections need no new book.

This is a representation for **width validation only**.
Neither array can recover which literal values occupy the
leaves. The directory lookup introduces a dependency on the
metadata before payload extraction. The concrete array lengths
exclude Lean object headers, construction scratch, the original
book and any rows cached after expansion. For the small number
of books per individual fixture the direct seven-byte signature
continues to offer the simpler and smaller representation.
