# Every valid spelling survives the reverse search

## Keep the quantifiers in the right order

Take a legal [forward run](ZstdOffsetRealization.md).
For its last suffix the empty witness exists. Inductively
a tail ledger consistent with a later repeat triple is
available even if that triple differs from the initial
one. The incoming transition proves nonemptiness after
prepending the selected tag. Hence the [bounded generator](ZstdChoiceOffers.md)
includes the desired offer. Only at the root must its
requirement hold at the true starting state.

[ChoiceComplete](../RCompress/Formats/Zstd/Reverse/ChoiceComplete.lean) produces the exact tagged witness and charge for
every legal run on a valid closed parse. Combined with
[reconstruction](ZstdChoiceCorrect.md), a computed
complete price exists precisely for an assignment with
that price and underlying token list. A history-blind
early check at each row would not satisfy this proof.

## Controls with different starts

[YProofStudy](../YProofStudy.lean) compares full forward assignment lists against the
surviving reverse ledgers from (1,4,8), (2,2,1) and (9,1,7).
Across 1,608 token paths there are 2,985 valid spells.
The distinct tag sets and charges agree. A further 18,858
intermediate records do not close at the given initial
history. Reproduce [YProof](Data/YProof.csv) with `lake exe YProofStudy | cmp - Research/Data/YProof.csv`. The gap motivates
stronger pruning with a proof for each rejected family.
