# Price a token incrementally without offset branching

## The incremental tariff

Use the [record identity](ZstdDeferredState.md) and
the [complete exchange law](ZstdDeferredEquation.md)
to cancel the explicit offset charge. [DeferredTariff](../RCompress/Formats/Zstd/Reverse/DeferredTariff.lean) proves
the new deterministic machine computes the forward
prediction under any legal expansion. With the source's
literal mode it projects to exactly the physical quote.
For normal paths this is also the emitted length.

The direct parser already constructs a rebasing and
issue witness for its chosen tokens. That witness is
independent of whether a particular predicted offset
assignment is valid. The module proves the reported
price projection and execution separately.

## Why one more argument is required

[UTariffStudy](../UTariffStudy.lean) checks every binary-input parse through nine
bytes. Of 4,811 parses, 4,715 are normal. The predicted
byte count is attainable on 4,797. The remaining
fourteen show why the pricing identity alone cannot
authorize emission. Reproduce [UTariff](Data/UTariff.csv) with `lake exe UTariffStudy | cmp - Research/Data/UTariff.csv`.
A complete planner must show such underestimates
are strictly dominated before they reach its output.
