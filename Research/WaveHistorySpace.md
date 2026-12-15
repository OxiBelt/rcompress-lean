# Bounded adjacent price storage

## Logical storage

[HistorySpace](../RCompress/Algorithms/Waves/HistorySpace.lean) replaces recursion over full prior labels with a forward
fold over [representative caps](WaveHistoryEvents.md). At a new
cap compare with the previous price list and prepend the fresh
labels in reverse order. `restore` relates the accumulated output
to any remaining suffix of the [reference sweep](WaveHistorySweep.md).
`output` proves list equality, preserving every witness and tie.

For K representative caps with at most B labels in each ordinary
frontier, `Bounded` certifies these charges.

| Quantity | Bound |
|---|---|
| Previous comparison prices | B |
| Adjacent current and prior prices | 2B |
| Potential equality pairs | max(K−1,0) B² |
| Accumulated output labels | KB |

The first row has an empty predecessor. For widths 2ʳ and
depths 0 through r, `dyadic` specializes the peak-depth profile
to B = r+1 and K ≤ 2ʳ. `bounded` admits other row limits for
other metrics. Keep task lengths and implementation storage
separate. A surviving task list can contain as many entries as
there are bytes. These bounds exclude the mode solver's tables,
references shared by the lists, the keys and allocator overhead.

## Handoff and evidence

Keep equality keys only for the previous frontier. Stream new
witnesses to a consumer that accepts increasing address demand
or retain them until selection. The proof permits reclaiming
old comparison tasks after copying any selected witness. Keep
the data needed by surviving lists alive under the selected
ownership model.

[WBatchStudy](../WBatchStudy.lean) compares both task lists and prices across 48 workloads.
There are 249 scheduler rows, a peak of 11 adjacent entries,
1,436 possible pair comparisons, 337 output plans and 6,604
task entries. All plans replay. Reproduce [WBatch](Data/WBatch.csv) with `lake exe WBatchStudy | cmp - Research/Data/WBatch.csv`.
