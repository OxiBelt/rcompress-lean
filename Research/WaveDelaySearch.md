# Joint history, fee and observed latency selection

## A choice with three bounds

Drive the [minimum-history planner](WaveVerifiedChoice.md)
with the [narrowed menu](WaveDelayMenu.md) and its representative
fees. Restore the supported original modes to the chosen task
list. [DelaySearch](../RCompress/Algorithms/Waves/DelaySearch.lean) proves that the result meets the fee and history
limits as well as the pending-byte bound observed by the sink.
The observation uses the actual retained history of the selected
operands.

Minimality quantifies over all other independent programs under
the external ceiling and all physical schedules with the required
lag. Compare each rival against the planner only after mapping
its tasks down. The map never increases the price. Restoring the
selected plan retains exactly the narrowed fee. This proves the
requested conditional optimum while other workloads can retain
their own budgets or complete frontiers.

The widest artificial mode is at most b+1. Hence the decision
search uses at most 1+⌊log₂(b+1)⌋ probes, even with a very large
physical menu width. Mode-table construction, inverse lookup,
reconstruction and output are additional. The pending-byte
metric excludes the planning passes.

## Independent check

[WLagChoiceStudy](../WLagChoiceStudy.lean) first enumerates 88,003 program and partition pairs
and collects 700 distinct triples across separate input
families. Each family is reused for six lag values, seven cap
values and thirteen budgets. All 3,276 answers matched the
oracle and 2,064 selected plans replayed. Columns three and
four of [WLagChoice](Data/WLagChoice.csv) repeat the same oracle sizes per lag and
must be counted only once per family. Reproduce with `lake exe WLagChoiceStudy | cmp - Research/Data/WLagChoice.csv`.
