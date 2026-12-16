# Dispatch safely across the history threshold

[SkylineSolver](../RCompress/Formats/Deflate/Learned/SkylineSolver.lean) tests the history condition against the effective allowance.
A failed test preserves the requested graph and budget and uses
the original substitution relation. It never increases the
allowance to make an optimization applicable. The two calendar
implementations agree exactly with each other. Both preserve the
complete baseline price set.

[JSkyPolicyStudy](../JSkyPolicyStudy.lean) includes both learned counterexample books. It checks
search results at history limits immediately below and at
saturation and a third larger allowance. Every emitted block is
read back with two following bytes. Reproduce [JSkyPolicy](Data/JSkyPolicy.csv) with `lake exe JSkyPolicyStudy | cmp - Research/Data/JSkyPolicy.csv`.

For a deterministic writer requiring older ties, retain the
[order-preserving solver](DeflateLearnedStability.md). The
candidate here can choose different physical distances at a
common price. The reported changed count includes both order and
witness differences.
