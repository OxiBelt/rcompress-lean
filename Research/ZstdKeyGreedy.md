# Most selective first can lose

## A greedy trap

Query zero against the ten words in [KeyGreedy](../RCompress/Formats/Zstd/Joint/KeyGreedy.lean). Six fail on byte
a. Five fail on b and five on c. No other byte rejects
a candidate. Starting with a therefore looks best. Its
four survivors split evenly between b and c, leaving at
least two candidates for a third probe. The total cost
is at least 10+4+2. Starting with b then c takes 10+5
and rejects the whole row.

The eight-key variant instead leaves two survivors after
a and one more after b. It uses eleven reads in four
ideally compacted width-four batches. Starting with b then
c takes twelve reads in three. Every possible complete
order is weakly dominated by at least one of these two
prices, and each price is attained.

## Verification and implications

The kernel checks the finite grid. Removing repetitions
using [trace inclusion](ZstdKeyNormalize.md) preserves the
first choice and weakly decreases both costs. This supplies
the universal claims. [ZGreedyGapStudy](../ZGreedyGapStudy.lean) groups the exact grid by the
first byte, numbered zero through four. The best values
in different cost columns need not share an order.
Reproduce [ZGreedyGap](Data/ZGreedyGap.csv) with `lake exe ZGreedyGapStudy | cmp - Research/Data/ZGreedyGap.csv`.

This is an artificial word population, sufficient to refute
a general selectivity claim. A heuristic using the current
distribution of actual parser keys deserves a separate
workload check.
