# Derive the capacity by distance count

## Arithmetic count

The four disjoint length categories have the following
enumeration lengths.

| Occupancy | Distance choices | Flag choices |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | D | 4 |
| 2 | D(D−1) | 8 |
| 3 | D(D−1)(D−2) | 32 |

[DeferredCount](../RCompress/Formats/Zstd/Reverse/DeferredCount.lean) proves the sum using the size of each inner
list, including the small cases by natural subtraction.
The expression grows cubically. It counts potential
records over an alphabet, without claiming every
pattern applies at a given source position.

[UCardStudy](../UCardStudy.lean) materializes only the small examples through
D = 10, then evaluates the formula up to the maximum
history. For D = 131,071 the naive integer layout
reserves just 3,161,052,414,131 unused codes out of
2^56 possibilities. Reproduce [UCard](Data/UCard.csv) with `lake exe UCardStudy | cmp - Research/Data/UCard.csv`.
The final column is zero where materialization was
deliberately skipped.
