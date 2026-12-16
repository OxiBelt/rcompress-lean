# Recover the exact frontier after screening

## Two different decompositions of the same problem

[AnchorCensus](../RCompress/Formats/Zstd/Reverse/AnchorCensus.lean) first filters parses using [price intervals](ZstdAnchorScreen.md),
then computes an exact assignment for each survivor
and minimizes prices. Any rejected parse is covered by
a surviving feasible explicit witness. Applying the
[free-end optimizer](ZstdAnchorPlanning.md) can only
decrease that witness's size. A surviving parse covers
every other assignment and schedule for the same tokens.

This proves equality of Pareto price sets with full-depth
joint search and the independent product domain. The
screening algorithm itself enumerates all parses within
the selected history allowance. The comparison does
not make its path count polynomial.

## Experiment and costs

[YCensusStudy](../YCensusStudy.lean) compares two widths for every binary source
through eight bytes. It reports per-length totals in
[YCensus](Data/YCensus.csv). All 1,022 requests agree, with 1,140 of 3,230
parse instances reaching the post-screen evaluation
and 1,060 efficient prices. Run `lake exe YCensusStudy | cmp - Research/Data/YCensus.csv`.

The prototype retains an explicit upper list and scans
it for each candidate. If P feasible parses and H upper
witnesses are materialized, the screen needs at most
P times H price comparisons after construction. This
count excludes enumerating paths, computing prices and
final selection. Ties in the upper list can be collapsed
when only costs are consulted. Workload evidence is
needed before choosing this architecture.
