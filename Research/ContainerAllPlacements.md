# Compute all placed directory spans together

A [single shared event stream](ContainerClockMerge.md)
can replace repeated threshold construction for
each insertion. [AllSizes](../RCompress/Formats/Container/AllSizes.lean) returns the complete vector
of ordinary directory spans in reverse physical
gap order. Index i counts the chunks after the
directory. The first result is for a trailing
directory. The last is for insertion before all
source chunks.

## Price is only one condition

The initial unshifted directory and the actual
selected shift must satisfy the appropriate
validity checks. A numeric price alone does not
authorize emission. `get_eq` identifies each
in-range lookup with the original selection,
including failure. `outside` rejects an excessive
index. `emit_eq` transfers the complete writer
result. Given the plain-source obligations, a
successful emission passes structural inspection
and attains the least directory span for its gap.

For m copied entries and n source chunks the
comparison bound is 33m+n+34. This accounts for
at most one additional moving address and n+1
queries. The count excludes any later serialization
and source-order tests. In particular, do not
materialize n+1 complete files to obtain the
price vector. Cache the vector once before looking
up many placements. The expression-level reference
lookup can recompute it.

## Evidence

[DSizeStudy](../DSizeStudy.lean) checks 18 workload families. For 282
candidate gaps it compares the span, selected
result and output with direct evaluation.
There are 273 successful placements. The empty
and all-padding families illustrate the distinction
between a numerical span and an admissible layout.
In the 64-raw-resource case, 65 spans run from
436 through 452 bytes with 705 comparisons under
a limit of 2,210. The repeated-metadata case at
that size has 42 copied rows and reaches 517
comparisons. These are directory spans. Final
file size also depends on the pointer in the footer.

Replay [DSize](Data/DSize.csv) with `lake exe DSizeStudy | cmp - Research/Data/DSize.csv`.
