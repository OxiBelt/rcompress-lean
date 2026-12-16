# At most 81 active factor entries

## Separate factor generation from combination

The [three reduced lists](ZstdFeasibleBasis.md) supply
coordinates. Precompute signed normalized literal and match
cost differences and the class-adjusted unresolved price
difference. For any active triple, add the three stored
values and compare the sum with the available difference
in committed prices. [SharedSamples](../RCompress/Formats/Zstd/Joint/SharedSamples.lean) verifies this factorization,
including the direction of the signed credit and the
feasibility check.

The three tables bound **active factor evaluations** by
81 entries. The preliminary status and terminal checks
are separate. Constructing index ranges, merging shifted
limits, reading the resulting tables and executing active
guards cost additional work. This version still combines
up to 1,095 triples after the table is available.

## Controls and accounting

[ZFactorSetStudy](../ZFactorSetStudy.lean) compares direct and shared tests through a horizon
of 131,072. At that horizon the 36 pairs have 11,942
potential triples before masking and early exit. Pricing
three entries afresh for every slot would use 35,826
evaluations. There are 1,394 cached entries with a maximum
of 58 for an individual pair. These are full materialization
counts. A short-circuiting implementation can do less.
Reproduce [ZFactorSet](Data/ZFactorSet.csv) with `lake exe ZFactorSetStudy | cmp - Research/Data/ZFactorSet.csv`.
