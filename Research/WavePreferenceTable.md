# Build sparse local frontiers

## A sparse construction

Map each compatible 64-bit code to a list of live
candidates. Walk the proposals from right to left.
Read the selected list, prune with the original local
insertion rule and store it back. A missing key reads
as an empty list.

[PreferenceTable](../RCompress/Algorithms/Waves/PreferenceTable.lean) proves the resulting map represents the same
key slices as [direct filtered evaluation](WavePreferenceSlice.md).
Lookup of a candidate's own address suffices for its
membership test. This proof uses the Lean standard
library hash-map laws. It assumes no distribution on
codes and no particular map iteration order.

[HMapStudy](../HMapStudy.lean) verifies every occupied and one additional
empty key for each configuration. At 512 proposals
and 89 represented groups the largest output bucket
has one witness in the well-separated case, against
89 with the constant key. Reproduce [HMap](Data/HMap.csv) with `lake exe HMapStudy | cmp - Research/Data/HMap.csv`.
This count excludes table resizing, hash computation
and retrieving the globally ordered result.
