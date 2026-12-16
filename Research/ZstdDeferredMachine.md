# Run the offset scan on the circular joint parser

## First search with the new machine

Use the standard bounded candidate graph, active
history allowance and direct issue scheduler. Substitute
the [deferred tariff](ZstdDeferredTariff.md). [DeferredMachine](../RCompress/Formats/Zstd/Reverse/DeferredMachine.lean)
connects the graph answer to execution and the predicted
price of each selected token list. The deterministic
tariff has exactly one internal encoding per token list.
The original offset branch factor has disappeared.

The search still ranges over competing token paths and
may retain many continuation states. Its final list
bound of input length plus one refers to efficient
solutions, excluding all interior rows and comparison
work. The measured ring and standard ring agree even
on the representatives and order returned.

[UResultStudy](../UResultStudy.lean) runs seven sources, two depths and two widths.
It checks the projection and direct program on all
39 fine-price winners. They are normal in this probe,
which motivates a general proof. Reproduce [UResult](Data/UResult.csv)
with `lake exe UResultStudy | cmp - Research/Data/UResult.csv`.
