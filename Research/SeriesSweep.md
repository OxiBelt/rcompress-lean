# Exact series frontiers by sorting marginal savings

## Model and algorithm

Use the [sum of bytes and maximum peak](SeriesPeak.md) model.
Each independent row now has at most two choices. With the
smaller-peak choice a and the other b, the row is infeasible
below a.peak. Above that floor its price is

```text
min(a.bytes,b.bytes) + [w < b.peak] × max(0,a.bytes−b.bytes)
```

A singleton has no step. An empty row makes the whole problem
infeasible. A longer row is outside this solver's domain.
[BudgetEvents](../RCompress/Core/BudgetEvents.lean) sums
these descriptions. The combined floor is a maximum and
all penalties add. No signed differences are required.

[BudgetCurve](../RCompress/Core/BudgetCurve.lean) proves
the exact minimum at every feasible cap w. The proof
constructs a schedule and shows every competitor fitting
the cap costs at least this amount. [BudgetPoints](../RCompress/Core/BudgetPoints.lean)
identifies precisely the efficient pairs. Include the bill
at the floor and one bill at every distinct positive saving
strictly above the floor. A positive saving makes every
smaller cap strictly more expensive. Elsewhere a smaller cap
already attains the same cost.

[BudgetSort](../RCompress/Core/BudgetSort.lean) removes zero
or inaccessible changes, then sorts the rest by decreasing
window. [BudgetSweep](../RCompress/Core/BudgetSweep.lean)
walks these events from the cheapest price. Emit only at the
first encounter with a given window. Charge *all* the equal
events to the next lower window. Finish with the minimum
peak and its total price. [BudgetFront](../RCompress/Core/BudgetFront.lean)
proves extensional equality with the independent efficient
schedule predicate. Output peaks strictly decrease and
there are at most n+1 points for n rows, including an
empty instance. Query the original fixed-cap selector at
a chosen point for a witness. Do not store a full schedule
for every point unless the caller needs them all.

## Cost and experiments

One linear pass builds at most n events. The final pass is
linear. [BudgetWork](../RCompress/Cost/BudgetWork.lean)
prices the stable merge recurrence in head comparisons.
For h zero if n≤1 and otherwise `floor(log₂(n−1))+1`,
at most nh comparisons suffice. The instrumented recurrence
returns exactly the mathematical merge sort and includes
the work of both children. Reference lists use recursive
calls and intermediate lists. The asymptotic model charges
word-sized arithmetic, one unit per comparison and linear
split and merge passes per level. It gives O(n log(n+1)+1)
work and O(n+1) auxiliary words with standard buffered merge
and an output cursor. The storage statement is a layout
estimate. The theorem bounds event counts, result length
and comparisons, excluding concrete runtime allocations.

`lake exe EventStudy` produces the [oracle and workload
trace](Data/EventStudy.txt). The nine-row palette includes
empty choices, equal prices, equal peaks, dominated entries
and both possible input orders. Across 66,430 instances up
to five rows, exhaustive evaluation of 579,195 schedules
recovered 54,152 frontier points. Both the sweep and the
all-caps algorithm matched every frontier.

At n=4,096, the distinct permuted workload used 43,710
modeled merge comparisons within the 49,152 bound. It gave
4,097 points. The tied workload used 40,704 comparisons for
only nine points. If a common jump is proved in advance,
[the two-cap rule](ZstdSeriesBills.md) is linear and can
be preferable. The last column charges upper bounds on
option visits to the baseline. These are different charge
types. They cannot directly be divided to infer acceleration.
