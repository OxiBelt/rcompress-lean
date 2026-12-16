# Bound calls and reconstruction by bucket occupancy

## Pair budget

For every input occurrence count its other bucket
members. Summing gives the number of ordered pairs of
different occurrences sharing a key. Inserting one
item increases the budget by twice its previous bucket
population. Since the local frontier cannot exceed the
population, the two comparisons per incumbent fit that
increment. [PreferenceGroups](../RCompress/Algorithms/Waves/PreferenceGroups.lean) proves the total bound and its
corollary n(m−1) for maximum occupancy m.

For restoration, conservatively charge each input the
entire final list for its bucket. This counts possible
ordinal comparisons before any short-circuit benefit.
It gives an additional nm bound. Both bounds omit map
operations. The list of source references and the sum
of logical bucket lengths each use at most n entries.
Physical allocation by a particular table implementation
needs separate measurement.

## Evidence

[HCapacityStudy](../HCapacityStudy.lean) sums occupancy products independently of the
per-occurrence projection. At 256 proposals and 256
possible addresses, maximum bucket size is two, the
ordered pair count is 238 and the measured full call
count is 170. Collapsing to one address yields 37,230
calls and an inspection budget of 35,072. Reproduce
[HCapacity](Data/HCapacity.csv) with `lake exe HCapacityStudy | cmp - Research/Data/HCapacity.csv`.
