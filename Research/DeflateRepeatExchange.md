# Exact exchange between the two short repeats

In the [count model](DeflateRunCounts.md), let R be
the price of code 16 including its two extra bits, and
S the price of 17 with its three. Use the test below
only when the corresponding prices are enabled. For a
positive width there are no 17s. Keep direct and long
counts fixed throughout this reduction.

## Exchange at capacity 30

Five 16s cover any length from 15 through 30. Three
17s cover 9 through 30. When 17 is enabled on zeros
and 3S ≤ 5R, replace every five 16s by three 17s.
The upper capacity is unchanged, the lower decreases
and there is a new opportunity to seed code 16.
**At most four 16s remain.** If 16 is unavailable,
the bound is automatic.

When 16 is cheaper per maximum width, the inverse
exchange needs two corrections.

1. Keep one 17 when the run starts fresh and both
   the direct and long counts are zero. Without that
   command a positive count of 16s could be illegal.
   In other cases the required floor on 17 is zero.
2. Let k be the number of whole triples above this
   floor. Write L for the original minimum length.
   Replace 3k occurrences of 17 by this many 16s.

```text
min(5k, 3k + floor((n−L)/3))
```

With all five per group there is no loss of upper
capacity. When the lower length binds, the reduced
number still covers n. The price cannot increase
since at most 5k occurrences are needed. **At most
three 17s remain**, or two when the floor was zero.

[RepeatTrade](../RCompress/Algorithms/RepeatTrade.lean)
checks a single exchange. [RepeatTradeCost](../RCompress/Cost/RepeatTradeCost.lean)
handles every group simultaneously with a constant
number of natural-number operations. [RepeatTradeBounds](../RCompress/Cost/RepeatTradeBounds.lean)
proves feasibility, the relevant small bound, price
nonincrease, preservation of direct and long counts,
and idempotence. These are existence bounds for an
optimum. An equally priced unreduced plan may exist.

## Why both corrections and both limits matter

[RepeatLimits](../RCompress/Experiments/RepeatLimits.lean)
uses complete code-length trees with these fields in
DEFLATE transmission order.

| Fields | R | S | Fresh zero length | Unique optimal (r,s) | Cost |
|---|---:|---:|---:|---:|---:|
| 3 5 0 0 1 2 4 5 | 5 | 8 | 34 | (4,1) | 28 |
| 2 4 0 0 1 3 4 | 4 | 7 | 30 | (0,3) | 21 |

Direct zero and 18 are absent. The first case forces
all four remaining 16s, the second all three 17s.
Without the seed rule the second case could be
incorrectly priced at 20 using five 16s alone. In a
separate 12-zero case, exchanging three of four 17s
for five 16s demands at least 18 zeros. Using three
16s and the one retained 17 works. These are run
witnesses with valid metadata, without assumptions
about the rest of a data book.

## Measured tradeoffs

Run `lake exe DZCouponStudy`. The [grid](Data/DZCoupon.csv)
varies both transmitted prices from zero through seven,
including absence. The direct and long prices before
extras are one. These are numerical tariffs and need
not jointly fill a tree. Test both predecessor states,
direct counts 0 through 3, r from 0 through 11, s from
0 through 9 and t from 0 through 2. Sample endpoints
and the indicated surplus transitions in the executable.

Of 1,145,392 legal combinations, 684,944 changed and
658,176 became cheaper. The largest saving was 66
bits. Command count fell in 508,592 cases and rose in
132,264. If command count is an independent objective,
keep the original candidate available and compare the
two costs per workload. The arithmetic is a pruning
rule for the single bit objective. A production port
must check intermediate products against its integer
width and retain the chosen stable tie order.
