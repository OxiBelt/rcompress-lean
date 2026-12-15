# A larger search domain for inserted metadata

## Domain

[PlacedSpelling](../RCompress/Formats/Container/PlacedSpelling.lean) permits the length octets and complete body bytes of both
inserted chunks to vary. Keep the original source chunks in their
specified writer form and use the selected footer convention. The
directory occupies a given gap and the footer remains last.
`Spelling.Legal` demands two chunk byte relations and the complete
structural relation. It does not assume that either spelling is
minimal or was obtained by the planner.

`correct` gives an equivalent local form on a plain source. The gap
must be structurally permitted. The directory must equal the source
template shifted by the **actual** size of the inserted index. The
footer must point at that gap and report zero or the actual file
size. The proof moves all affected addresses, including the first
metadata echo, while leaving the captured headers unchanged. The
opposite direction proves wire syntax, ordering, exact directory
equality and closure. `standard` embeds a selected canonical
placement in the larger domain.

## Checks and implementation

[MFormStudy](../MFormStudy.lean) spells each directory field at one common width and each
footer field at another, varying both from one through nine. The
formal domain allows widths to differ within a chunk as well.
Four gaps, two payload patterns, both footer conventions and
both size-reporting modes give 2,592 attempts. The 16 invalid
reported sizes illustrate the need to check numeric fit before
encoding at a fixed width. The test also leaves addresses at
their original values. Exactly 644 such files survive, all at
the final gap where no resource moves. Reproduce [MForm](Data/MForm.csv) with
`lake exe MFormStudy | cmp - Research/Data/MForm.csv`.

Fixed widths in the test generator make the expected displacement
available before emission. The generator is for bounded tests and
may produce invalid bytes. A real alternative must verify all field
limits and any displacement-dependent references. The domain leaves
source rewriting, resource reordering, optional directory omission,
padding beyond the footer, and compression of source contents to
separate analyses.
