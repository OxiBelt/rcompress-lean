# One pointer threshold for all positive insertions

## Fixed targets without trial placements

[SourceLimit](../RCompress/Formats/Container/SourceLimit.lean) assigns a chunk or full-resource pointer t the requirement
t+1, and a hash name the requirement zero. Take the greatest
requirement over the shared headers in the source. A positive
insertion at position g fixes every reference exactly when this
maximum is at most g. The strict edge matters because a resource
beginning precisely at the gap is moved.

The proof is a two-sided equality on parsed source items. No
uniqueness of decoded dictionary contents is assumed. It applies
also to an input with an unresolved reference. The scalar gate
checks address preservation, not whether the reference resolves.
For a successful source this supports the stronger
[execution transfer](ContainerGapSemantics.md). Width zero is
excluded from the equivalence because it leaves every address
unchanged regardless of position.

## Implementation

A maximum over one source scan can be shared by all gap queries.
`work` proves the bound of 16 references per writable source
chunk and the bound 2^63 on the threshold. Store the latter in
an unsigned word. The largest legal pointer can produce a
threshold too large for any encodable directory address. Do not
wrap the successor into 63 bits. In reverse query order the
positions passing this gate form a prefix, as `beyond` proves.

[NBoundStudy](../NBoundStudy.lean) compares the original list with an explicit reference
transformation for every tested position and six positive widths.
It includes a full list, an external hash, and an internal address
at 2^63−1. Of 6,768 comparisons 4,614 satisfy the fixed criterion.
The examples test parsed reference fields independently of
compressed payload validity. Reproduce [NBound](Data/NBound.csv) with `lake exe NBoundStudy | cmp - Research/Data/NBound.csv`.
