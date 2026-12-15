# Two prices recover a whole long-command column

Consider an initially unseeded run of n zeros. Hold
the prices of 16, 17 and direct zero fixed. Vary
the symbol price l of code 18 between zero and seven,
with zero disabling it. Write F(l) for the exact
minimum including all extras, using absence when there
is no valid plan.

## Formula

For n < 11 all entries equal F(0). Otherwise let
q = floor(n/138) and u = ceil(n/138). For 1 ≤ l ≤ 7
there is always a solution and

```text
F(l) = min(F(7) − q(7−l), u(l+7)).
```

This also works at multiples of 138 and arbitrarily
large n. Store F(0) separately. A very cheap code and
a disabled code have different semantics.

[LongPrices](../RCompress/Spec/LongPrices.lean)
proves linear price change on fixed counts whenever
the new tariff permits them. [CurveBounds](../RCompress/Cost/CurveBounds.lean)
combines two inequalities.

1. Every optimum at seven uses at least q long commands.
   Reprice it at l to save at least q(7−l). The all-long
   solution at l gives the other upper bound.
2. By [long-command bracketing](DeflateLongBracket.md),
   either the all-long solution is optimal at l or an
   optimum uses q codes. In the latter case reprice that
   optimum at seven. It costs at least F(7).

[PriceEndpoints](../RCompress/Algorithms/PriceEndpoints.lean)
uses the two observed prices to answer every legal
query, preserving failures as well as bits.
[EndpointRuns](../RCompress/Cost/EndpointRuns.lean)
proves that neither observed value alone determines
the column over the full input range. At length 141
two tariffs from valid complete metadata give absence
at zero but prices 28 and 17 at seven. Two others
give 28 at seven but disagree at zero, 705 versus 846.
The lower claim concerns these observations alone.
It does not exclude other encodings of the response.

## Experiments and port boundary

`lake exe DZCacheStudy` checks [319 run lengths](Data/DZCache.csv)
and all 512 price triples at each length. The [short
check](Data/DZCacheQuick.csv) uses `--quick`. Compare
every reconstructed price with an independent invocation
of the arithmetic minimizer. Count distinct answer
vectors at each length. The endpoint pairs always
have the same count as the full vectors. There are
21,801 classes summed over lengths. The largest observed
count is 161 at 281. These numerical tariffs include
ones outside prefix capacity.

The disabled-only count is smaller at 53 lengths.
The seven-only count is smaller at 308. These are
finite observations. The formula is proved without
the length cap. With known n, an implementation can
charge the two solves once and answer subsequent
prices with arithmetic. For a single isolated query
a direct solve can be preferable. The all-alphabet
search repeats these queries inside the metadata
loop. Its cost also depends on which residual capacities
are feasible before consulting the column.
