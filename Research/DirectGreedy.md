# Optimal direct packing with an executable witness

## The exchange argument

Given a legal direct issue, the [scan](DirectCarry.md) can
consume it starting from any occupancy with at most one extra
charge. After its first byte, continuing in place has a strict
advantage in charged waves over a fresh issue. Opening a new
wave instead gives equality with a fresh issue. The remaining
lanes fit after one fresh lane. The [continuation order](DirectOrder.md)
preserves the initial comparison to that fresh alternative.
Induct over an arbitrary partition. This proves the scan count
is a lower bound even if the scan cuts through its competitor's
issues.

## Attainment

[DirectGreedy](../RCompress/Algorithms/Waves/DirectGreedy.lean) keeps a reversed list of fully committed tasks and
one open issue. When the next operand cannot continue,
finalize the old issue and begin a one-byte issue. Otherwise
append just the new lane to the open suffix. `Open.more`
preserves a split into scheduled bytes and an allowable
unfinished suffix. At the end one last close and reversal
gives `optimal`. The initial empty state never emits a
zero-length task.

One pass and a fixed number of integer fields suffice for
counting. The task witness requires one cell per issue and
a final linear reversal. A consumer can finalize earlier
tasks online. Only one fixed direct mode is covered. Multiple
fees and forwarding stages need the separate general solver.

## Controls

[DGreedyStudy](../DGreedyStudy.lean) enumerates words up to six bytes over one literal and
three distances at six widths. The independent list oracle
finds 290,346 legal partitions. The greedy ledger returns
112,284 issues across 32,766 inputs, always an optimal
partition and always the scalar bytes. 13,032 inputs had a
tie in issue count. Reproduce [DGreedy](Data/DGreedy.csv) with `lake exe DGreedyStudy | cmp - Research/Data/DGreedy.csv`.
