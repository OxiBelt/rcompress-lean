# A minimum directory among all legal spellings

The [span model](ContainerDirectoryPrice.md)
prices ordinary shortest fields. Longer legal
spellings alter the physical shift and can change
the directory it is necessary to encode. A local
argument that shortest varints are individually
good would not suffice.

[DirectoryChoice](../RCompress/Formats/Container/DirectoryChoice.lean) specifies a candidate byte string by parsing
it as a directory chunk. Its actual length must
reproduce the shifted addresses of the template.
For every such candidate the shortest representation
of those same values fits in its space. The least
fixed-point inequality then places the selected
span below the candidate length.

## Existence and refusal

Moving addresses and the repeat pointer can only
decrease at a smaller span. The proof also bounds
the row encodings, copied fields and aggregate
payload. A writable solution at a larger shift
therefore supplies the required validity and size
bounds for the least shift. Check that selected
directory before writing it. `optimal` proves
its spelling has the prescribed length and is no
longer than any legal candidate. `impossible`
proves an exact refusal condition.

This is a minimum for one directory template at
one insertion position. Changing the physical row
order or rewriting the resource headers changes
the problem. A port must preserve the copied header
bytes, use checked address arithmetic and include
the outer length field in the price.

## Proposal oracle

[DPlaceStudy](../DPlaceStudy.lean) tries 128 candidate shifts and 16
combinations of optional extra zero groups for
each of eleven templates. The choices independently
affect the repeat pointer, row pointers, header
lengths and outer field. Of 22,528 proposals,
132 reproduce their own required values and 119
of those are longer than the selected spelling.
Eight templates admit solutions. The other three
fail the feasibility check. The finite proposals
test implementation behavior. The theorem ranges
over every accepted chunk spelling.

Replay [DPlace](Data/DPlace.csv) with `lake exe DPlaceStudy | cmp - Research/Data/DPlace.csv`.
