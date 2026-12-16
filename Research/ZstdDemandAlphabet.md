# Count reverse states in the requested alphabet

## Keep the alphabet local

Choose the domain D of possible requested distances in
the suffix. Add a wildcard to obtain M=D+1 fields.
The [structural restrictions](ZstdBoundarySpace.md) give
four families of nonempty keys. Identity allows M³ triples.
Each of the two swaps fixes one bound slot in D, chooses
a distinct neighbor from M−1 fields and leaves one field
arbitrary. Predecessor insertion fixes the final slot
and allows M² choices elsewhere.

[DemandAlphabet](../RCompress/Formats/Zstd/Reverse/DemandAlphabet.lean) enumerates this family and proves coverage and the
list length M³+2D²M+DM², or 4D³+7D²+4D+1. This count
excludes the impossible key. List length counts entries
with multiplicity if the input alphabet contains repeats.
An implementation can index by a sparse set instead of
allocating this cubic envelope. No claim is made that a
single input retains all states simultaneously.

## Controls

[YSpaceStudy](../YSpaceStudy.lean) uses distance alphabets of size zero through eight.
The direct list and its distinct normalized images have the
same cardinality in each trial. At eight distances 2,529
records replace 2,916 choices before restrictions. Reproduce
[YSpace](Data/YSpace.csv) with `lake exe YSpaceStudy | cmp - Research/Data/YSpace.csv`.
