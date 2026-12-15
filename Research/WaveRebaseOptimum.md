# One maximal program covers every schedule

## The missing direction

Retain the parse, the true history cap C and a menu of issue modes.
A rival may choose an arbitrary [legal multiple](WaveRebaseFamily.md)
at each lane. Such a program can reverse the order of neighbouring
parents on one dependency chain. Pointwise improvement is insufficient
in general, as the [reversal example](WaveChainOrder.md) shows.

Write P for the original parent map, U for the rival and V for the
maximal rule. Let a ≼ b mean a = Pᵏ(b) for some k ≥ 0. At every i
we have V(i) ≼ U(i), by factoring the rival into the word covering i
and comparing its hop count with the maximal admissible count. Only
**V** needs to preserve ≼. Given Vⁿ(i) ≼ Uⁿ(i), use

    V(Vⁿ(i)) ≼ V(Uⁿ(i)) ≼ U(Uⁿ(i)).

This choice of the intermediate term handles a rival with completely
irregular jumps. The induction crosses arbitrary match boundaries.
Taking powers of two, then prefix maxima, gives a weakly earlier
allowable start for every mode at every end position. Induct on the
last issue to transport the same tasks in the same order.

## Exactness

[RebaseOptimum](../RCompress/Algorithms/Waves/RebaseOptimum.lean) proves `Program.keeps` and `Program.replay`. The reverse
inclusion is simpler. The maximal rule belongs to the family when
the parse is valid and C covers every mandatory distance.
`union` includes the infeasible case and `optimal` gives the exact
antichain of prices under any of the proved monotone metrics.
The equality of schedule sets is independent of a choice of prices.

Compute the maximal stream once and reuse the ordinary scheduler.
This replaces a potentially factorial factor with one operand per
byte. A production handoff must cost address generation, loads and
retention separately. A price depending on the chosen address,
rather than only the mode sequence, needs a separate argument.
Changing the parse or allowing accidental equal-byte substitutions
also changes the comparison class.

## Replay

[WOptStudy](../WOptStudy.lean) varies five mixed-copy patterns, four widths, seven limits
and twelve deterministic, irregular rules. Of 311,640 boundary
comparisons 77,754 moved strictly earlier. All 10,260 rival frontier
plans replayed to the original output. The sample weighted minimum
at fee 3+2r decreased in 1,498 of 1,680 comparisons. Reproduce
[WOpt](Data/WOpt.csv) with `lake exe WOptStudy | cmp - Research/Data/WOpt.csv`. These are paired model observations on this
design grid, with no independence or CPU speed assumption.
