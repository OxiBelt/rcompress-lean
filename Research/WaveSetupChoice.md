# One cached dispatch threshold per match

## Crossover without a per-probe quotient

Let A be the address setup cost per byte and S the cost per
generated run. At cap c ≥ d the grouped price is
S min(⌊c/d⌋,⌈n/d⌉). Compare with nA. When S = 0 choose runs.
Otherwise precompute q = ⌊nA/S⌋. If n ≤ qd, runs never lose.
In the remaining cases choose runs precisely when c < (q+1)d.

[SetupChoice](../RCompress/Algorithms/Waves/SetupChoice.lean) proves this reduction, handles both zero fees and proves
monotonicity of the branch decision. Compute the threshold when
several cap queries share the same token stream and fee table.
Use checked products, a sufficiently wide accumulator or an
equivalent division comparison. The prototype uses exact
naturals and stores an optional threshold per token.

`lanes` generates per-byte operands in order. `preserved`
proves that even an arbitrary cached decision preserves the
consumer's result. `Paid` permits a fresh binary decision at
each match occurrence, and `minimum` proves that summing
the individually cheaper choices minimizes the total at the
given cap. Equal literal and consumer work is omitted.
This model excludes testing, storage, branch and cache costs.
If setup is precomputed for only one use those extra costs can
outweigh a local saving.

## Enumeration

[WSwitchStudy](../WSwitchStudy.lean) checks six inputs and nine fee vectors on all feasible
caps through 64. Across 3,249 queries it compares against 58,194
assignment prices. There are 784 strict mixed wins. For A=1
and S=3 separately, the 361 queries cost 26,833 units using
per-byte addressing, 20,322 with runs and 14,370 under adaptive
selection. The adaptive scheme improves on both uniform choices
strictly in 167 of these queries. Reproduce [WSwitch](Data/WSwitch.csv) with `lake exe WSwitchStudy | cmp - Research/Data/WSwitch.csv`.
These are arithmetic costs on a deliberately mixed grid.
