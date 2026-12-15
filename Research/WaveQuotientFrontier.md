# The exact isolated history and issue frontier

## Charge actual demand

For one valid isolated match, one positive-width mode and a
permitted history H, compare pairs (c,b) componentwise. In
`Attained`, c is exactly the largest address distance present
in the independent program and b is exactly the length of a
legal schedule. A consumer has no reason to retain a point
that is weakly worse in both coordinates and strictly worse in
one. [QuotientFrontier](../RCompress/Algorithms/Waves/QuotientFrontier.lean) implements this definition independently of the
formula for the output list.

The key lemma `equivalent` replaces efficient attainment by
minimality of feasible upper bounds. A program below an upper
bound can be charged its actual demand and issue count. A
minimal upper-bound pair must then be attained exactly, or it
would have been improvable. Conversely, tightening a program's
own cap leaves its legality intact.

## Construct the whole list

Use the [indexed record table](WaveQuotientIndex.md) through
K = ⌊H/d⌋. Map each pair (k,B) to (kd,B). At a recorded k, B
is the smallest fee at that cap, and inverting B requires
exactly k multiples. Thus neither coordinate can decrease
without increasing the other. Conversely the [inverse](WaveQuotientPrices.md)
forces every minimal fee budget to use its first sufficient
multiple. `complete` proves the two directions, including
K = 0. The exact count is the rank of K.

For the chosen pair regenerate the maximal operands at kd and
use [full batches](WaveHistorySpectrum.md) followed by a residual.
The table needs one entry per survivor. A direct lookup needs only
the rank parameters. The proof neither prices address generation
nor transfers across a neighbouring match. Revisit both before
using the method in a larger pipeline.

## Independent cross-check

[WActualStudy](../WActualStudy.lean) enumerates all operand streams and every legal issue
partition. It groups by actual cost and performs a quadratic
pairwise dominance check. The 1,620 comparisons span six lengths,
three original distances, six ceilings and fifteen modes. Across
418,040 program and plan pairs the 1,284 reported survivors all
replay to the scalar output at the predicted demand. Reproduce
[WActual](Data/WActual.csv) with `lake exe WActualStudy | cmp - Research/Data/WActual.csv`.
