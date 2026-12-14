# Exact window versus dictionary frontier

The objectives here are declared window size and retained
LZ dictionary bytes, both minimized. Resource transfer,
wire length and table bytes are separate costs. This result
prices resolved address traces against a set of permitted
window exponents, with no change to the static tables.
Use the [admission summary](BrotliSourceBudget.md) and
the ordinary or extended grid `S(j) = 2^j−16`, j from
10 through a caller-supplied cap.

## Geometry

Let A = S(i) be the original window, D the original dictionary
length, R and J the summary floors for the window and the
retained suffix. The first candidate starts at the least j
with S(j) ≥ R. If this exceeds the cap the frontier is empty.
[BudgetGeometry](../RCompress/Cost/BudgetGeometry.lean)
proves the invariants used here for every accumulated summary.

There is no exchange if some shared reference pins A, no
static word was observed or the least static slack is zero.
Keep just the first eligible window. Retain J if no static
word was observed, otherwise D. These choices cover all
others in both objectives.

In the other case R = A. Put T equal to the minimum observed
positive static slack and C = min(T,D−J). With a unique slack
and T ≤ D−J, growth can pass C. In every other case C is a
hard ceiling. For any feasible window B let K be the retained
suffix. [ExchangeLaw](../RCompress/Cost/ExchangeLaw.lean)
proves the following identities.

```text
K = D − min(B−A,C)
B + K = A + D + max(0,B−(A+C))
```

Until the plateau, each byte saved in the dictionary requires
exactly one more byte of window capacity. The grid can
overshoot. A final larger window may reduce dictionary storage
even if it increases total capacity. Ranking by the sum alone
would lose that choice.

## Output-sensitive algorithm

If the plateau is permitted, stop at the **first** exponent
whose size reaches or exceeds A+C. Otherwise stop at the
**last** exponent whose size does not exceed A+C.
Intersect this upper endpoint with the policy cap. In
the nonexchange case set the endpoint to the first
candidate before intersecting.

[TradeInterval](../RCompress/Cost/TradeInterval.lean) computes
the lower and upper endpoints by integer logarithms.
[TradeCover](../RCompress/Cost/TradeCover.lean) proves that
every other admitted pair is dominated or tied.
[TradeFront](../RCompress/Cost/TradeFront.lean) proves
strictly decreasing suffixes within the interval and exact
Pareto membership. This uses constant-size endpoint arithmetic
plus one emission per returned pair. A port must check that
A+C+16 is representable before taking a logarithm, and clip
exponents to policy before shifting. The two original
large-window maxima have sum plus 16 below 2^63.

[TradeRange](../RCompress/Experiments/TradeRange.lean)
connects to independent address equality. It proves a
53-point abstract witness, without assuming those positions
can be materialized. It also shows why a minimum alone loses
information. With A=1,008 and D=1,000, a static reference
at position 1,800 allows (2032, 208) as well as (1008, 1000).
Adding a static reference at 1,900 rules out the second
exponent. Both sites have distance 2,500.

## Oracle

Run `lake exe BTradeStudy` to regenerate the [72 grids](Data/BTrade.csv).
At source exponents 10, 11 and 12, vary dictionary length
from zero through 4,100 at eight specific values, apply caps
10, 11 and 14, and take all 225 ordered pairs of fifteen
boundary sites. For each window the oracle enumerates suffixes
from zero until address equality holds, then compares the
surviving pairs by all-pairs dominance. Larger suffixes at
that window cannot be efficient.

The 16,200 comparisons matched. Of these 5,128 had no
feasible target, 9,594 had one, 1,398 had two, 71 had three,
and nine had four. Of 12,639 efficient pairs, 1,030
increased the sum of declared window and retained suffix
relative to the source. This validates the address search.
Execution and dictionary byte preservation require
additional proofs.
