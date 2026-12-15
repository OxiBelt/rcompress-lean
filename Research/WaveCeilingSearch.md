# Bisection with equal-view intervals

## One answer can discard a whole interval

Let m be the ordinary midpoint and [l,u) the equivalence interval
containing m. On success search the part strictly below l. On
failure continue from u. Clamp to the current half-open search
range. The two possible subproblems are no larger than those in
[ordinary bisection](WaveBudgetSearch.md). The clamps in [CeilingSearch](../RCompress/Algorithms/Waves/CeilingSearch.lean)
also guarantee structural progress on an uncertified region
function. Correct answers require `Stable`, including monotonicity
and equality on the discarded interval. `constant` supplies that
contract from the [whole-parse intersection](WaveCeilingIntervals.md).

Each decision still runs a price scan and computes an intersection.
Cache the mandatory distance and width bound. Consider precomputing
per-distance effective lengths if probing repeatedly. In an abstract
model with a common cost P per decision and extra intersection
charge R per interval decision, the grid totals favour this method
only if 21053 R < 10059 P. With variable scan costs sum the
individual charges. Neither model measures host throughput.

## Why the method can lose

`extra` is a kernel-checked counterexample on [0,20) with first
success at 5 and one nontrivial class [9,11). Ordinary bisection
probes 10, 5, 2, 4. Cutting the high end back to 9 after the first
success gives probes 10, 4, 7, 6, 5. A smaller residual interval
does not guarantee a shorter path for a particular target.

[WSkipStudy](../WSkipStudy.lean) compares both answers to a scan of full plan costs.
For example at width 24 with copy distances 1 and 3, lengths
51 and 73 separated by a literal, fee 3+2r and budget 24, both
select cap 17. The interval method requires six probes against
five. The final column of [WSkip](Data/WSkip.csv) stores the first such witness
in each affected row, with the tail distance, budget, answer,
plain count and interval count separated by slashes. Across
10,032 queries there are 5,222 wins and seven losses in probe
count. Reproduce with `lake exe WSkipStudy | cmp - Research/Data/WSkip.csv`. This grid uses the natural
2w−2 upper bound raised to cover mandatory distances.
