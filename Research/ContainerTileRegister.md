# Reaching the exact one-word limit

The [streaming ranker](ContainerTileRank.md) uses three
future counts. Storing A(n+3) beside the index wastes
part of the 64-bit domain. [TileRegister](../RCompress/Formats/Container/TileRegister.lean) maintains the four
counts ending at A(n) instead, holding the initial
all-ones window through the first three bytes.

## Exactness on the guarded domain

On a resource, advance by three bytes to recover the
first interval length. Add the original last lane for
a hidden resource, then advance once more. A pad advances
once. The modular `BitVec 64` step provably maps packed
ideal states to packed ideal states. A distinct bound
uses monotonicity and kernel-checked adjacent values to
establish A(103) < 2^64 < A(104). This lifts the
reported value and last count to natural numbers on
every successful return. The streaming guard rejects
exactly the words with span above 103. A discarded step
may wrap. Never consume its candidate result before
testing the extent.

`optimal` transfers the [information bound](ContainerTileMinimum.md)
to arbitrary checkpoint schemes for the family at known
extent satisfying the serialization limits. A single
64-bit **saved index** suffices through 103 bytes.
No such scheme works beyond this threshold. The live
state additionally stores four lanes and an extent.
The earlier lookahead implementation could maintain
exact counts only through 100 bytes. This is a storage
and representability comparison. A table or wider
arithmetic remains possible.

## Evidence

[TRegStudy](../TRegStudy.lean) compares all four successful lanes, the rank
and restoration against the natural-number definitions
on small and boundary cases. Of 5,467 probes, 4,187 fit
and 1,280 exceeded the extent bound. The final admissible
population is 12,838,379,155,664,179,785. Each append
performs at most four fixed-width shifts of the count
window. The executable still uses a natural extent.

Replay [TReg](Data/TReg.csv) with `lake exe TRegStudy | cmp - Research/Data/TReg.csv`.
