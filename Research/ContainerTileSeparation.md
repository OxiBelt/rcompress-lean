# Distinguishing histories by trailing directories

A byte offset does not tell an incremental reader which
headers occurred before the interruption. Consider the
[padding and resource family](ContainerTileFamily.md)
indexed in [the counting study](ContainerTileCounting.md).
Close each prefix by appending a directory and footer
compiled for a second prefix of the same length.

## Why the suffix works

[TileSeparation](../RCompress/Formats/Container/TileSeparation.lean) first proves a general splice law. For a plain
source admitting the trailing placement with a writable
directory, all of its advertised source positions are
independent of directory size. The footer address also
remains fixed for any second such source at the same
cursor. The layout checker therefore accepts the splice
precisely when the copied directories agree. This
argument separates syntactic framing from the subsequent
comparison of advertised headers.

For n variable tile bytes the cursor is 9+n. It suffices
that this quantity and 2+14(1+⌊n/4⌋) are both below
2^63. The second charge allows up to nine offset bytes
and the remaining header fields per resource, including
the initial resource. It is a conservative serialization
bound. The tile directory records both positions and
visibility. Its inverse also needs the extent to recover
trailing padding. Hence `recognizes` accepts exactly
equal words at a common extent. The separation needs
only one closing suffix per word, without a combinatorial
search for distinguishing continuations.

## Test and consequence

[TTrailStudy](../TTrailStudy.lean) crosses every pair through twelve variable bytes
under both footer conventions. Both ordinary framing
and a two-packet reader are exercised. The full framing
parser accepts all 26,714 byte strings. Exactly 502 pass
inspection. In 1,132 failures the position lists coincide.
Thus a future reader cannot discard the visibility bit
while retaining exact suffix validation, even with the
cursor and all positions known. The experiment measures
decisions, with no host throughput implication.

Replay [TTrail](Data/TTrail.csv) with `lake exe TTrailStudy | cmp - Research/Data/TTrail.csv`.
