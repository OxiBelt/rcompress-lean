# Pricing the actual parser rows

## A fixed candidate domain

When search depth is restricted, compare the two solvers
on exactly the same legal route set. [ContextProfile](../RCompress/Formats/Zstd/Joint/ContextProfile.lean) characterizes
their common efficient set after physical projection and
bounds the length of the result by source length plus one.
The full-depth proof separately compares them with the
[physical product oracle](ZstdStoredOracle.md).

## Trace the search

[ZStatsStudy](../ZStatsStudy.lean) uses five synthetic inputs at widths four and eight,
17 buckets, depth three and history allowance 24. It excludes
the empty boundary row from retention totals. All 17 final
price pairs are preserved and every new witness replays.
Summed labels over the nonterminal rows fall from 10,308
to 532. Successor proposals fall from 20,643 to 1,752.

The stronger search uses 2,789 ordered comparisons. After
the decoder-room and terminal-status screens, 1,727 calls
reach factorization. Their three candidate lists total
19,728 samples. These counts do not include construction
of the lists, arithmetic setup, position storage or the
rest of the execution pipeline. Charging one factor probe
like a complete successor proposal would be unjustified.
Reproduce [ZStats](Data/ZStats.csv) with `lake exe ZStatsStudy | cmp - Research/Data/ZStats.csv`.

The diagnostic retains all rows for counting. The [actual
solver](ZstdContextSolver.md) uses a ring. Test a cheaper
early comparison and tighter correlated price bounds
before committing to one physical strategy.
