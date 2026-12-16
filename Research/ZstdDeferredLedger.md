# Collect settled charges in one reverse pass

## One pass for both outputs

Evaluate each older-copy update once. Cons surviving
entries onto the recursively collected tail and add
the amounts of the settled entries. [DeferredLedger](../RCompress/Formats/Zstd/Reverse/DeferredLedger.lean) proves
the two projections equal the independent list filter
and sum. The total of settled and remaining costs
equals the old list evaluated on the correct entering
anchor and literal status.

For an [ordered list](ZstdDeferredOrder.md), the
pairwise survivor theorem preserves order under the
filter. The new copy's own entry goes first. Literal
updates preserve all fields used by the order. These
facts are independent of the numeric size of the
settled total.

[ULedgerStudy](../ULedgerStudy.lean) checks six older distances against lists of
length zero through three. Each update is compared at
343 entering triples and two inherited literal counts.
Reproduce [ULedger](Data/ULedger.csv) with `lake exe ULedgerStudy | cmp - Research/Data/ULedger.csv`. In particular, a full
three-entry list does not require carrying a fourth
entry to the next step.
