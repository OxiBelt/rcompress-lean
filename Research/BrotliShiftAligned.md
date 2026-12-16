# Exactly resuming at a proven source boundary

[AlignedSource](../RCompress/Formats/Brotli/Scalars/AlignedSource.lean) needs a syntactic alignment proof only for the source and a matching byte count for the target. No target parse or successful matching assumption is needed. The proof uses length preservation to split the output equation.

A cut between 192 and 255 with shift one is a counterexample to treating arbitrary packet ends as word ends. A chunk implementation must buffer unresolved bytes or carry equivalent parser state. The sufficient condition is deliberately conservative. Some partial cuts happen to work for particular data.

[LTBoundaryStudy](../LTBoundaryStudy.lean) records the checks in [LTBoundary](Data/LTBoundary.csv). Reproduce with `lake exe LTBoundaryStudy | cmp - Research/Data/LTBoundary.csv`.
