# Compose reduced records over complete paths

## An invariant on total charges

At each token store the reduced residual and accumulate
its payment alongside prior payments. [PriceReverse](../RCompress/Formats/Zstd/Reverse/PriceReverse.lean) proves
that evaluation at every earlier boundary agrees with
the [original deferred scan](ZstdDeferredAccount.md).
The copy step uses the unchanged emptiness indicator
to select its ordinary or final tariff. The proof does
not require that the individual payments occur at
the same token.

All retained targets remain within the cap of a valid
original parse. This gives a legal scope for using
the [54-bit code](ZstdPricePacked.md) during search.

[ICarryStudy](../ICarryStudy.lean) explores an alphabet of a literal and five
copy choices, including distances 61 and 62. At length
six, 46,656 traces give 1,741 original and 460 reduced
records. All 279,936 inherited-price checks at that
length match. Reproduce [ICarry](Data/ICarry.csv) with `lake exe ICarryStudy | cmp - Research/Data/ICarry.csv`. These
counts describe distinct offset states over the whole
synthetic family, independent of any particular row.
