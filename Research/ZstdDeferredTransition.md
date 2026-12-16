# Update the compact pattern directly

## Change the order without duplicating distances

A literal sets the first positive flag. A copy at the
first target replaces that entry. At the second target
it moves the second to the front and exchanges the
orientation of any third entry. A new distance inserts
at the front and may evict the third record. [DeferredTransition](../RCompress/Formats/Zstd/Reverse/DeferredTransition.lean)
proves complete agreement with the [list update](ZstdDeferredCopy.md)
on all valid patterns.

## Counterexample found by the proof

An earlier attempt cleared the old terminal flag when
prepending a new distance to a one-entry list. Start
with target four, no literal and the terminal flag set.
Prepending a copy at distance five leaves target four
unresolved. The new first command is nonterminal and
the second must remain terminal. Dropping its flag
would add an unwanted offset update on closure.
The corrected rule retains it and a kernel test rejects
the alternative.

[UAdvanceStudy](../UAdvanceStudy.lean) tests every pattern through six distances
against a literal and every in-range distance plus a
fresh one. At size six this gives 32,840 updates.
Reproduce [UAdvance](Data/UAdvance.csv) with `lake exe UAdvanceStudy | cmp - Research/Data/UAdvance.csv`. This step verifies
retained state. Transition charges still come from
the already verified ledger.
