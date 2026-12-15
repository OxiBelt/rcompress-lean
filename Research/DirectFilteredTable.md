# A circular parser with certified match filters

## Certified substitution in a row

Factor an arbitrary valid row into an edge, a successor and
a coding offer. Obtain a [replacement edge](DirectMatchFilter.md)
of the same length. First transport the offered coding step to
the replacement at that successor. Then substitute a retained
successor of identical coding state and no-worse direct profile.
Transitivity relates the resulting proposal to the original.
Every constructed row uses an actual legal edge.

[FilteredTable](../RCompress/Algorithms/Waves/FilteredTable.lean) formalizes the reduced step. For the circular implementation
define the mathematical contents of an age by the output of
the earlier iteration that wrote it. Prove the ring invariant
for every write. Strong induction on processed suffix length
gives coverage. The same maximum displacement bound suffices
as in the [unfiltered ring](DirectRing.md). No data from a
discarded successor edge is necessary to perform a step.

## What can change

`prices` and `equal_prices` prove identical global sets
including the same admitted parse domain, positive width
and true ceiling. Ties can change tag or distance selections.
A consumer requiring deterministic wire identity across
strategies needs a common tie order or a stronger theorem.
`delivered_with` proves output folding for every selected
solution despite these differences.

[PSelectedStudy](../PSelectedStudy.lean) compares exhaustive per-edge filtering and interval
filtering on an additive tariff and exhaustive per-edge
filtering on a stateful tariff. The 96 workloads per model
retain 218 additive and 185 stateful prices in aggregate.
The additive token and span implementations changed 78 and
one witness respectively. The stateful implementation changed
109. All observed choices agreed on bytes. Reproduce [PSelected](Data/PSelected.csv)
with `lake exe PSelectedStudy | cmp - Research/Data/PSelected.csv`.
