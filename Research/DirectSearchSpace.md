# Bounds on joint parser rows and witnesses

## Count labels, then paths

For one suffix let S cover the coding states possible at this
coordinate. Suppose the bit charge of each viable code path is
at most B. At a fixed state and charge the two-number direct
profile is totally ordered, so at most one representative can
survive. This yields S(B+1).

For a second bound fix a state and a direct profile instead.
The bit charges are totally ordered. The closed price is at most
the remaining n output bytes and the saving threshold is below
the direct width w. This yields S(n+1)w regardless of the
magnitude of a charge. [SearchSpace](../RCompress/Algorithms/Waves/SearchSpace.lean) proves both injective projections
and their combined bound. A representation can use any proven
cover of the possible states. A finite-state size is not assumed
for arbitrary coding relations.

Every token advances and the coding derivation stores one tag
per token. Hence the two witness lists each have at most n
entries. Multiplying this conservative length by the label
count over the [live horizon](DirectGraphHorizon.md) overcounts
shared tails but avoids assuming them. Transient candidates,
the hash index, table storage and the output still need separate
accounting.

## Checks

[PSpaceStudy](../PSpaceStudy.lean) tests 48 workloads on the full table and verifies both
projections on every row. It uses the **observed** maximum
retained charge for the bit cap comparison. The 6,398 retained
labels in aggregate represent 49,824 path token occurrences.
Peak labels at one coordinate are 22. The experiment counts
1,317,271 candidates before pruning, making early offer
elimination worth investigating. Reproduce [PSpace](Data/PSpace.csv) with `lake exe PSpaceStudy | cmp - Research/Data/PSpace.csv`.
The logical counts are not unique live allocations.
