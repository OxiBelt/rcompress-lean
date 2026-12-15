# Complete an undersubscribed book in one pass

Start with the [tentative book](PrefixTieMix.md), or
any positive lengths with the correct total of used
and free slots. Assume at least two observed symbols.
For current depth d, deepest level b and residual g,
the leaf owns m = 2^(b−d) slots. Compute

```text
new depth = max(1, b − floor(log2(m + g)))
new residual = m + g − 2^(b−new depth).
```

[FillSlack](../RCompress/Algorithms/FillSlack.lean)
proves the new depth is positive and no larger than
the old. If the new depth exceeds one, its slot
mass is greater than the residual. No further
shortening of this leaf can ever fit because the
residual only decreases.

[SlackPass](../RCompress/Cost/SlackPass.lean)
propagates this invariant over the vector. The
weighted price decreases strictly whenever the
algorithm spends capacity, using positivity of
the weights.

## Why the final gap must close

Choose any deepest remaining leaf, of depth h.
If h is one, two leaves already fill the available
space. Otherwise the final gap is less than 2^(b−h).
Each leaf's mass is divisible by that same quantity,
as is total capacity. The only possibility is zero.
[NoRoom](../RCompress/Prefix/NoRoom.lean)
proves both cases and [FilledBid](../RCompress/Prefix/FilledBid.lean)
gives a complete bounded code with the previous
strict loss bound.

[GapDecision](../RCompress/Cost/GapDecision.lean)
also proves the original tentative book is optimal
exactly when its gap is zero. A positive gap permits
strict improvement. This is a characterization for
the crossing algorithm. A different complete tree
need not be optimal. The integral certificate of
the tentative book succeeds exactly at zero gap.
When the gap was positive, the completed result
loses at most M−2 bits relative to the optimal cost,
where M is the largest frequency.

## Results and use

`lake exe PSealStudy` uses the same [65,872 profiles](Data/PSeal.csv)
as the tie experiment. The pass improved 12,790
prices by one bit each. It gave 62,579 optimal results.
The largest remaining gap was one bit. Choosing the
better of forward and reversed order reached 64,903
optima. Both orders missed in the remaining 969 cases.

One additional ordered pass with one logarithm per
active position suffices, without sorting. It can
be skipped at zero gap. A mutable implementation can
replace depths in place. Keep the remaining mass in
a type wide enough for depth-b capacity. Detect
overflow before combining capacity with a leaf mass.
The formal guarantee is on payload objective and
resource counts. Real costs of the price reductions,
branches and data movement need separate study.
