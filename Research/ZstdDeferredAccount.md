# Close the reverse scan against the forward tariff

## The equality used by the parser

A literal advances the unresolved leading-literal
condition. A copy pays its own predicted charge at the
incoming anchor and advances that anchor for the
suffix. Suffix pricing restarts at literal count zero.
The reverse algorithm [collects fees](ZstdDeferredLedger.md)
when their required predecessors become known.

[DeferredAccount](../RCompress/Formats/Zstd/Reverse/DeferredAccount.lean) proves these recurrences coincide. It relates the
suffix emptiness test to the length of the request list,
thereby charging the true final copy without an update.
The total is the forward offset tariff on the predicted
trace for every syntactic token list. This includes
nonnormal parses. They still need normalization for
emission.

[UBillStudy](../UBillStudy.lean) compares both directions at eleven path lengths,
twelve seeds, three inherited literal counts and three
initial histories. All 1,188 comparisons agree. At
1,024 tokens the 36 paths with zero inherited literals
leave 1,311 bits for final settlement out of 305,391
total offset bits. Reproduce [UBill](Data/UBill.csv) with `lake exe UBillStudy | cmp - Research/Data/UBill.csv`. These
aggregates exclude the length columns and headers.
