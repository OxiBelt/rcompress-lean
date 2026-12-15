# One formula for a repeat and literal mixture

After fixing the counts of other commands, suppose
those commands can cover any length from L through H.
The run needs n positions. Reject L > n. Set the
remaining need A = max(0,n−H) and room B = n−L.
Always A ≤ B. The new variables are d direct commands
and k occurrences of one repeat covering 3 through u
positions, u ≥ 3.

[TwoTerms](../RCompress/Spec/TwoTerms.lean) states
the constraints. Require d+u k ≥ A and d+3k ≤ B.
Charge dD+kR with D and R the full prices for available
commands. Set a price to zero only to disable a command.
This model assumes the predecessor requirement is already
resolved by the fixed counts. Reserve a direct value
or an explicit zero command before applying it if needed.

## Derivation

For fixed k take d = max(0,A−u k). Write q = floor(A/u)
and h = ceil(A/u). Every feasible solution has an equal
or cheaper feasible solution among k = 0, q and h.

- From h onward d is zero. Moving back to h is optimal.
- Before h, each full repeat replaces u direct commands.
  If R ≥ uD and direct is available then k = 0 wins.
  Otherwise move forward to q. Its minimum consumption
  is at most A, hence it fits B.

[CountCorners](../RCompress/Algorithms/CountCorners.lean)
proves the price comparisons and [CountLine](../RCompress/Algorithms/CountLine.lean)
checks the filter including infeasibility. It is unnecessary
to price all three candidates.
[RepeatFormula](../RCompress/Algorithms/RepeatFormula.lean)
implements this selection.

1. If the repeat is absent or direct is present and
   R ≥ uD, try k = 0.
2. Otherwise, if 3h ≤ B and either direct is absent
   or R < (A mod u)D, try h.
3. Otherwise try q. In every branch recompute d and
   check both capacities and both availability rules.

[LineMinimum](../RCompress/Cost/LineMinimum.lean)
proves the formula succeeds exactly when any solution
exists and gives the exact minimum. [LineLimits](../RCompress/Cost/LineLimits.lean)
proves that for u ≥ 6, 3h ≤ B reduces to A = 0 or
B ≥ 3. This includes the six- and ten-position short
repeat limits. It would be wrong to assume rounding up
always works. [LineCases](../RCompress/Experiments/LineCases.lean)
exhibits A = 2, B = 2 versus B = 3. A repeat cannot
be used in the former, even with a much cheaper price.

## Checking the solver

Run `lake exe DZLineStudy`. The [grid](Data/DZLine.csv)
compares both implementations with a separate enumeration
of every direct and repeat count that could fit. It
includes u of 3, 4, 5, 6, 10 and 138. The last uses
the same lower limit of three as the other rows and
is a generic interval test. Actual code 18 has minimum
eleven and is treated separately.

Of 144,000 rows, 1,712 were impossible. The formula
returned zero repeats on 36,946, the positive floor
quotient on 35,322 and the next count on 70,020.
Always rounding up missed 44,372 feasible minima through
infeasibility or a larger price. This combines disabled
commands, integral boundaries and genuine price losses.

For a port compute quotient and remainder together.
The formula uses constant arithmetic and temporary
storage under fixed-width operations with checked
products. The mathematical proof uses unbounded naturals.
Counting divisions and multiplications separately may
favor a small table on fixed workloads.
