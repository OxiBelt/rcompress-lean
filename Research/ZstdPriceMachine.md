# Close the smaller machine at an identical scaled price

## Replace the carried component

Retain the compact delayed-length state. Substitute
the [normalized transition](ZstdPriceReverse.md) for
the pending list, extract the explicit fee as before
and accumulate the early payments. The changed state
transfers to the old pricing equation after final
settlement. [PriceMachine](../RCompress/Formats/Zstd/Reverse/PriceMachine.lean) proves equality of the closed cost
for every syntactic token path, both literal modes
and every initial repeat triple.

[IMachineStudy](../IMachineStudy.lean) compares five distance patterns at nine
lengths and four histories. The 45 paths produce
20 different running totals, with a maximum observed
shift of five bits. Every final settlement agrees.
Reproduce [IMachine](Data/IMachine.csv) with `lake exe IMachineStudy | cmp - Research/Data/IMachine.csv`. A parser comparing partial
records has to include the appropriate residual state
in its key. A raw comparison of running bit counts
across different states could discard an optimum.
