# Exact label decomposition on a bounded graph

## Parse domain and base state

Use the existing [candidate graph](../RCompress/Algorithms/CandidateGraph.lean).
Coordinates include preset bytes. Each edge is independently
checked against the source. An indexed copy must also correspond
to a retained source position in the bounded visit list.
A viable row requires a complete suffix route, the [coding
derivation](DirectLabels.md), a mandatory distance no larger
than the given history cap and its canonical continuation
profile. Terminal pricing is intentionally delayed. A code
state invalid for closing the current block can still become
valid after an earlier token.

[DirectPaths](../RCompress/Algorithms/Waves/DirectPaths.lean) proves that once the input ends, only the empty suffix
with the initial code and profile remains. `unfoldRow` and
`next` establish the predecessor factorization both ways.
Every edge advances and remains within the input. Token-level
history admission composes by conjunction with suffix admission.

## Reference and limits

`paths` first enumerates every valid expansion independently,
then filters by the indexed edges. `paths_iff` proves exact
domain membership. The oracle should not be used to implement
the efficient parser. Full graph coverage follows from the
existing theorem when minimum length is at least three and
the visit budget covers the window. Shallow indexed results
are exact only for the specified graph unless a separate
coverage argument applies.

[PPathsStudy](../PPathsStudy.lean) checks eight suffix sources with a preset, four hash
sizes and eight visit depths. The 256 controls have 4,914
initial parses and 12,626 suffix parses. 93 restrictions are
strict. All 32 controls at depth sixteen recover the full
list under the sixteen-byte window. Reproduce [PPaths](Data/PPaths.csv)
with `lake exe PPathsStudy | cmp - Research/Data/PPaths.csv`.
