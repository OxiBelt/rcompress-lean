# One spelling covers all rivals at a fixed gap

## The hidden coupling

Shortening a length field alone does not prove the body can be
shortened. Directory addresses refer to the displaced suffix. The
[larger grammar](ContainerPlacedSpelling.md) can select a different
displacement entirely. [SpellingDominance](../RCompress/Formats/Container/SpellingDominance.lean) first obtains the least admissible
directory span at the same gap. Moving addresses by a smaller
nonnegative displacement cannot increase any required pointer
width. The minimum payload price is therefore bounded by the
actual directory payload size, including overlong field spellings.
Monotonicity and the grammar lower bound on varint length give
the corresponding comparison for the outer length.

For the footer, the pointer is fixed at the directory start and
the size field takes at least one byte. Writing zero attains the
lower bound even when the other file reports its actual size.
The corresponding outer length cannot grow either. These four
coordinate inequalities imply weak improvement in file length,
index availability and the [joint peak](ContainerPeakComposition.md)
for **each** reader. They also mean equality of file lengths
forces equality in all four coordinates. Logical layout choices
including an exact short footer size can tie in these metrics.

## Checks and costs

[MMinStudy](../MMinStudy.lean) spans the three-resource fixture, a moving-address
threshold, repeated metadata and padding. It varies both sets of
field widths from one through nine and tries both size policies.
Of 2,430 attempts, 2,223 are structurally admissible and extract.
All 15 file ties preserve all three price triples. Streaming
pressure improves in 756 cases. The maximum observed savings are
88 file bytes and 64 bytes until directory completion. Reproduce
[MMin](Data/MMin.csv) with `lake exe MMinStudy | cmp - Research/Data/MMin.csv`.

A planner can use the original least-span computation without
enumerating redundant fields. This reduction preserves these
coordinates for fixed encoded source chunks. It does not cover
a requirement to preserve the exact original bytes, require a
reported size, regularize alignment or minimize data-dependent
instruction counts. Changing those constraints can change the
frontier.
