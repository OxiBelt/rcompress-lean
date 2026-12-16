# Bound preference calls under sparse routing

## Count only full preference tests

For one insertion, a candidate in another bucket cannot
stop the search or remove an element of this bucket.
Dropping such candidates can only remove tests.
[PreferenceGrouping](../RCompress/Algorithms/Waves/PreferenceGrouping.lean) lifts this argument over the ordered input and
instruments the insertion pass. It also proves the
[ordinal tags](WavePreferenceTicket.md) leave the
comparison count unchanged.

[HWorkStudy](../HWorkStudy.lean) checks 80 configurations with several degrees
of collision. With 128 proposals over 37 represented
groups, the constant key makes 5,042 calls, the same
as the list. A well-separated key makes 114. With
128 distinct incomparable candidates, full separation
makes zero preference calls against 16,256 on one list.
Reproduce [HWork](Data/HWork.csv) with `lake exe HWorkStudy | cmp - Research/Data/HWork.csv`.

## Costs outside the theorem

The selector still has to compute keys, update the
table, retain source references and restore order.
The constant-key case incurs all that additional work
without eliminating any preference calls. This negative
result motivates a cutoff. The optimal cutoff depends
on workload and implementation costs.
