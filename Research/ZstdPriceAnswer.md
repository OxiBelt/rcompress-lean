# Transfer the complete internal price frontier

## Equivalence at the level of attainable prices

The [closed prices](ZstdPriceMachine.md) agree for
each path. Lifting this identity through independent
rebasing and execution choices gives equality of the
attained and efficient internal price domains.
[PriceAnswer](../RCompress/Formats/Zstd/Reverse/PriceAnswer.lean) also rules out an obstructed parse for a reduced
winner. Its coalesced path would have smaller scaled
cost under the original machine and therefore under
the reduction as well.

[IProofStudy](../IProofStudy.lean) compares 30 cases varying width and cap.
All 51 efficient prices match and no change of token
witness occurred. Reproduce [IProof](Data/IProof.csv) with `lake exe IProofStudy | cmp - Research/Data/IProof.csv`.
Equality of the theoretical sets does not require this
agreement of tied representatives. Preserve any extra
tie-breaking requirement separately.
