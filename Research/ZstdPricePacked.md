# Pack the price observation in 54 bits

## A smaller object with a different contract

Use [three distance fields and three flags](ZstdPricePattern.md)
in radix D+1 with eight high flag combinations. The
code space is bounded by 8(D+1)³. [PricePacked](../RCompress/Formats/Zstd/Reverse/PricePacked.lean) proves the
54-bit bound and recovers the reduced pattern exactly.
The accompanying already-paid amount is separate.
Combine it with the recovered state to observe the
same price at any incoming history and literal count.

This construction does not contradict the
[56-bit lower bound](ZstdDeferredMinimum.md) for the
entire list. It identifies detailed states after early
payment. No minimality claim is made for arbitrary
representations of the price function. Both widths
round to seven separate bytes. Potential benefit
comes from state sharing or packing alongside other
fields.

[IPackStudy](../IPackStudy.lean) tests caps from zero through 131,071, sampling
up to five low and three high distances at each. For
the full cap the sample has 11,233 original states and
1,585 residual codes. Reproduce [IPack](Data/IPack.csv) with `lake exe IPackStudy | cmp - Research/Data/IPack.csv`.
Compare emitted token traces separately when output
identity matters.
