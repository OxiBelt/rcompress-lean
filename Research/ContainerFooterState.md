# One-pass footer and repeat tracking

In the extended profile, closure requires a
single footer, a final position under the selected
padding policy and valid size and directory claims.
The directory also observes the position of the
first repeated metadata chunk. See [RFC 9841
§§8.4.9–8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.9).

[FooterCarry](../RCompress/Formats/Container/FooterCarry.lean) starts with a summary containing a singleton
log of footer observations, the last relevant
position and the first repeat. Project the footer
part to three cases. Before a footer it is absent.
At the first footer retain its fields. A later
chunk invalidates it unless this profile permits
trailing padding and that chunk is padding.
An invalid state remains invalid. The repeat
position is set on the first occurrence only.

## Why location uniqueness matters

A full list check can compare a stored footer
offset with the final offset. A transition that
forgets the footer position instead relies on
later relevant chunks having distinct positions.
Physical frame offsets increase because every
chunk occupies at least one byte. This establishes
the premise even for zero-body padding.

A kernel-checked negative case assigns both a
footer and the following pad offset five. The
full offset comparison passes while the strict
streaming update rejects. Such a list cannot be
the locations of a serialized frame. Do not
feed aliased or truncated offsets to the optimized
representation. It keeps a fixed number of fields
with natural offsets in the model and performs one
step per chunk.

## Checks

[OCloseStudy](../OCloseStudy.lean) enumerates 39,062 combinations of chunk
lists through length six and two policies. At the
actual size and directory pointer zero, 907 pass
the closing condition. The finality summary is
invalid in 35,062 cases. Each trace also checks
two other size and pointer combinations, plus
the first repeat address. These are component
checks, not complete archive acceptance counts.

Replay [OClose](Data/OClose.csv) with `lake exe OCloseStudy | cmp - Research/Data/OClose.csv`.
