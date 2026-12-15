# A certified backward recurrence

## Establish the row invariant

A live position calls [the predecessor expansion](DirectExpansion.md)
on all its retained edges and prunes the result with the witness
preorder. A terminal position returns just the empty suffix.
`step_ok` proves the invariant assuming all later rows are
available. `tree_ok` uses induction on the remaining expansion
budget. Every edge advances by at least one byte. Thus at most
the remaining input length in edges is enough to reach the end.

[DirectRows](../RCompress/Algorithms/Waves/DirectRows.lean) also proves that additional fuel never changes the returned
list, including witnesses and tie order. `recurrence` permits a
child computed with a different sufficient bound. `same` only
needs agreement at indices j with

    i < j ≤ input.size
    j−i ≤ max(1,limits.maxLength).

This is the dependency horizon for a circular implementation.
It bounds the number of distinct positions whose values matter
for the next step. Label storage and retained paths require
additional accounting.

## Checks

[PRowsStudy](../PRowsStudy.lean) compares minimal and excess fuel as well as the
[complete product](DirectOracle.md) on six sources, four visit
budgets, four widths and four history caps. The 384 queries
produce 698 intermediate survivors, 426 efficient final labels
and 105,194 reference combinations. All final witnesses replay.
Reproduce [PRows](Data/PRows.csv) with `lake exe PRowsStudy | cmp - Research/Data/PRows.csv`. The recursive form recomputes
shared subtrees. Use it only on short controls.
