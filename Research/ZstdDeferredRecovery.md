# Emit complete frames from the deterministic ring search

## Replace the planner at the proven boundary

Take the winning tokens from the projected deterministic
answer. The [normality theorem](ZstdDeferredPrices.md)
gives the structural condition. The
[admission proof](ZstdDeferredAdmission.md) supplies
the required price set. [DeferredRecovery](../RCompress/Formats/Zstd/Reverse/DeferredRecovery.lean) instantiates the existing
token-only interface. No second optimization over
offset assignments is needed by the frame writer.

[USmallSweepStudy](../USmallSweepStudy.lean) covers sources of length zero through twenty
at two widths and a fixed bounded depth. It checks
direct output, wire length and decoder results for
credits zero, one below the exact length, the exact
length and one above. For an empty source the first
three checks coincide. The 31 frame alternatives
include six plain cases. Reproduce [USmallSweep](Data/USmallSweep.csv) with `lake exe USmallSweepStudy | cmp - Research/Data/USmallSweep.csv`.

The small regression sweep bounds verification cost.
A separate stress experiment extends into larger rows.
The size of an individual pricing state gives no bound
on the number of distinct states generated at a vertex.
