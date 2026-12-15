# A larger zero-payload family at a fixed byte position

The fixed-region family reserves a fixed amount of padding
for each resource. Permit any order and count of three
basic chunks instead. Begin with the four-byte signature,
extended flags and one visible raw empty resource.
That common nine-byte prefix guarantees resource presence
even when all further chunks are padding.

| Tile | Encoded bytes | Cost |
| --- | --- | ---: |
| Empty padding | 00 | 1 |
| Visible empty resource | 03 02 00 00 | 4 |
| Hidden empty resource | 03 02 00 01 | 4 |

[TileWords](../RCompress/Formats/Container/TileWords.lean)
calculates each cost from the header and chunk writers.
For a suffix of extent n, the prefix ends at 9+n, regardless
of the number of resource chunks. At most floor(n/4) later
resources can contribute entries. Padding increments the
next position without adding a row. Each resource adds its
position and the complete four-byte word as its copied header.

This is a decoder stress language. It includes consecutive
zero-length padding chunks. [RFC 9841 §8.4.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.1)
directs writers to use a longer pad for a longer gap.
Keep that writer choice separate from recognition of
repeated padding. The one-byte tile representation here
makes the combinatorics and adverse parser work explicit.

## Recoverability

At the current base, the next entry can point to that base
only if the next tile is a resource. Comparing its fourth
byte identifies the visibility flag. Otherwise, with
positive residual length left, the next tile must be a
pad. The inductive proof handles the empty list and
trailing padding using the common length. This proves
injectivity without observing any payload. The number of
resources and visibility flags are part of the unknown
input. Giving those to the receiver for free would change
the question.

A separate recursive generator lists exactly the words
of length n. [TWordStudy](../TWordStudy.lean) checks every
word through 20 tile bytes. For each length, two independent
sets count original wire images and directory pointer-plus-
header sequences. All 8,155 cases matched, including 6,904
containing at least one hidden resource. At n = 20 there are
2,871 distinct histories. The study checks the syntactic
prefix before any closing directory. Replay
[the table](Data/TWord.csv) with
`lake exe TWordStudy | cmp - Research/Data/TWord.csv`.

A scanner for this restricted family needs only the
current offset and at most one header comparison per
resource when given the directory. Delayed validation
requires preserving the choices or rereading them.
The counting oracle is exponential in n and intended
only for small tests.
