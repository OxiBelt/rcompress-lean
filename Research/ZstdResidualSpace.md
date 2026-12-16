# Row alignment and coding space

## A sparse state space

Let i be the row and n the source bytes still represented
in its suffix. Write L(i) and C(floor(i/3)) for the two
[exact header counts](ZstdExactClasses.md). The number
of possible coding profiles is at most

    (15(n+1)+1) L(i) C(floor(i/3)).

There is one raw state plus at most fifteen delayed classes
per unfinished length. The viable state theorem in [ResidualSpace](../RCompress/Formats/Zstd/Joint/ResidualSpace.lean)
aligns the machine's remaining position with i. The standard
same-state order then needs at most another factor (n+1)w
for issue count and remaining room at width w. These are
upper bounds before reachability, and omit token witnesses,
the input index and the outer row history.

## Allocation controls

[ZSpaceStudy](../ZSpaceStudy.lean) checks three sources across all fifty rows and
round-trips the [49-bit field key](ZstdResidualProfile.md).
At position nine of the twenty-byte input the bound permits
434,400 labels while only 58 are present. The largest
observed live row has 107 labels. Reproduce [ZSpace](Data/ZSpace.csv) with `lake exe ZSpaceStudy | cmp - Research/Data/ZSpace.csv`.

Avoid allocating the full Cartesian product. A sparse
collection can use the key for equality and account
separately for retaining candidates with different paid
amounts or decoder room.
