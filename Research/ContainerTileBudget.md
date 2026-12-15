# Inverting checkpoint budgets

The [width formula](ContainerTileExact.md) permits
another direction of evaluation. Given a w-bit rank
field, the largest extent in the arithmetic domain is

    min(2^63−1, max(3,
      floor((10468093703335306837 w + 10889576825030012134)
            / 6557026941221840936))).

The lower clip handles all-padding words. [TileBudget](../RCompress/Formats/Container/TileBudget.lean)
proves that this endpoint fits and every larger
in-domain extent fails. For the serialization regime
`admitted` identifies the exact decision with the
checkpoint sufficiency predicate. A single decision
can instead compare the product on the extent side
with the numerator on the width side. The latter
fits 128 bits for every unsigned 64-bit budget.
`test_eq` proves guarded fixed-width execution.

## Workload frontier

Consider m positive queries, each with extent at
least four, sharing a budget. Count wide products,
divisions, additions, wide comparisons and extra
cached bytes. Narrow comparisons, range guards and
shared input storage are outside this model.

| Plan | Products | Divisions | Adds | Wide tests | Cached bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct products | 2m | 0 | m | m | 0 |
| Store numerator | m+1 | 0 | 1 | m | 16 |
| Store clipped cutoff | 1 | 1 | 1 | 0 | 8 |

The direct plan spends no persistent cache space.
The cutoff needs a setup division and only a narrow
test per extent. For m = 1, caching the numerator
is dominated by direct evaluation. For m ≥ 2 all
three plans survive. `Budget.frontier` proves this
for the declared charge vectors. `Budget.correct`
proves that all policies agree with exact widths.
The vectors model explicit reuse strategies and
do not describe compiler optimizations or elapsed time.

[TBudgetStudy](../TBudgetStudy.lean) varies 16 budgets and batch sizes 1, 2,
16 and 256. It also checks the cutoff and adjacent
values, including the high-bit guard and the largest
unsigned budget. For a 64-bit budget and 256 clustered
queries, 148 fit under all three plans.

Replay [TBudget](Data/TBudget.csv) with `lake exe TBudgetStudy | cmp - Research/Data/TBudget.csv`.
