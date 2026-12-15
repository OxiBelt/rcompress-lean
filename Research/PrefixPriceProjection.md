# Exact residual capacity from dyadic moves

The [two-sided repair experiment](PrefixTwoSides.md) found that
frequency order affects how much space is left at a price crossing.
At a fixed code price, the available one-step shortenings have
specific slot costs. A positive cost is a power of two. Disabling
a move contributes zero. Here the objective is to use as much
room as possible with those available moves. No assumption about
the final metadata price enters this objective.

## Why sorting makes greedy selection exact

[DyadicOrder](../RCompress/Prefix/DyadicOrder.lean) proves a
subset theorem for a broader class of lists. Each later nonzero
value must divide each earlier one. The selector consumes a value
if it fits. The proof bounds the effect of changing the available
room by a common multiple of all later values, then exchanges
the first decision with that of any competing sublist.
`Dyadic.optimal` proves maximum occupied space, and
`Dyadic.exact` characterizes zero residual by existence of a
perfectly fitting sublist.

Order is material. With room two, processing [1,2] consumes one
and cannot take two. Processing [2,1] leaves zero. The witness
`arbitrary_order_fails` is checked in Lean. For the actual
crossing stakes, `Bid.chain` derives divisibility from descending
positive weights. `across_orders` compares all permutations,
and `exact_subset` recovers the criterion for a full crossing.

## Avoiding a full sort when only the price gap is needed

[DyadicBudget](../RCompress/Prefix/DyadicBudget.lean) discards
zeros and counts powers by exponent. At exponent j, with h offers
and k slots, take min(h, floor(k/2^j)) and debit that amount times
2^j. Start at the largest exponent. `Dyadic.closed` reduces the
whole run of identical offers to one operation.
`sufficient` and `attains` prove both directions of optimality.
`Bid.equals` proves equality to descending-frequency mixing.

With depth cap b and m live weights, the bucket vector has length
b. There are at most m exponent events and b debit decisions.
A direct implementation can count in b indexed counters, using
one visit per offer and one per exponent. The reference histogram
and list accesses carry their own traversal costs. A gap alone
does not identify the selected symbols. To recover them, record
the number selected at each depth, make a second pass over the
original indices and choose a deterministic tie order. Verify
support and scatter code lengths back to their original symbols.
The proof here prices the gap. Subsequent filling, tie choices
affecting metadata and global weighted optimality are separate
questions.

## Executable comparisons

[POrderStudy](../POrderStudy.lean) prices all 65,872 positive
histograms in its depth and symbol grid, using 7,194,944 subset
offers. Sorting strictly improved the residual on 3,293 inputs.
A zero residual occurred on 56,375. The filled sorted trials
matched the independent optimum throughout this small grid.
It cannot establish a universal optimum.

[PBudgetStudy](../PBudgetStudy.lean) compares 307,923 bounded
problems with enumeration of 8,957,949 subsets. The bucket rule
improved on the input-order residual 50,193 times. A separate
six-symbol sweep compares the formula to actual mixing. The
[order table](Data/POrder.csv) and [bucket table](Data/PBudget.csv)
are reproducible with the following commands.

```bash
set -eo pipefail
lake exe POrderStudy | cmp - Research/Data/POrder.csv
lake exe PBudgetStudy | cmp - Research/Data/PBudget.csv
```
