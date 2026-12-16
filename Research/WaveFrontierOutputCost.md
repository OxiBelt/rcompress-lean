# A quadratic lower bound from surviving labels

## A cost that persists after branch removal

The [new offset machine](ZstdDeferredMachine.md)
bounds one pricing transition. The existing frontier
still inserts proposals one at a time. When insertion
increases the length, no previous label dominated
the new one and no previous label could be removed.
Every prior label incurred both comparison directions.

[FrontierOutputCost](../RCompress/Algorithms/Waves/FrontierOutputCost.lean) proves the total over insertion is at least
n(n−1) for n remaining entries. In a length-decreasing
step the claimed bound decreases. In a growing step
the necessary 2n new comparisons cover the increase.
The bound applies to the list procedure and counts
calls to the preference relation.

## A concrete failure of scale

[HCostStudy](../HCostStudy.lean) measures width eight, depth three, allowance
sixteen and seventeen hash slots on a period-four
source and a binary source with value (i²+floor(i/7))
modulo two. The routine [HCost](Data/HCost.csv) ends at length twenty.
Reproduce with `lake exe HCostStudy | cmp - Research/Data/HCost.csv`. For the larger experiment run

```sh
lake exe HCostStudy --extended
```

| Binary source length | Retained across rows | At root | Root lower bound | Sum of lower bounds |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 18,295 | 2,997 | 8,979,012 | 40,618,872 |
| 22 | 38,538 | 5,715 | 32,655,510 | 163,017,944 |
| 24 | 87,838 | 11,702 | 136,925,102 | 772,137,040 |

The extended Lean run independently reproduced the
row counts. Large totals can coexist with a short
final price list. This motivates routing comparisons
by state. The lower bound does not estimate CPU time
and does not apply to a different selection algorithm.
