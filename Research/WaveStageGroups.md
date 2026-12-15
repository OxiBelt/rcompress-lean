# Three descriptors for a whole unit chain

## Grouped construction

The [witness](WaveStageWitness.md) below the cutoff has
floor(s/R) full-depth issues, at most one intermediate-depth
issue, and a run of depth-zero singles. At the cutoff it has
full-width issues and at most one clipped final issue. The
latter branch also handles R = 0 without division by zero.

[StageGroups](../RCompress/Algorithms/Waves/StageGroups.lean) proves `compact` as an equality of ordered task lists.
`changes` counts adjacent unequal modes. The bound of two is
about transitions between modes actually issued. Empty groups
must be skipped. `summary` derives total lanes and price from the
group counts and `correct` specializes this to every useful
budget. Endpoints with zero output are covered.

## Implementation and evidence

A direct query returns at most three descriptors, each with
a repeat count, mode and number of active lanes. This is a
constant count of arithmetic operations under bounded word
assumptions. The count representation grows with the number
of bits required to store the input length. A native executor
can loop over the three runs without materializing individual
tasks. The example's list expansion is intended for validation.

[WGroupsStudy](../WGroupsStudy.lean) checks both full reconstruction and adjacent transitions
for lengths through 1,024. For the four very large lengths per
exponent it inspects only the bounded descriptors, including at
2^120+13. Seventy-four tested prices require two changes in this
construction. These large inputs test natural-number arithmetic,
without asserting wire legality of such a match. Reproduce [WGroups](Data/WGroups.csv)
with `lake exe WGroupsStudy | cmp - Research/Data/WGroups.csv`.
