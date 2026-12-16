# Reconstruct every tagged solver witness

## What an internal witness establishes

[ChoiceCorrect](../RCompress/Formats/Zstd/Reverse/ChoiceCorrect.lean) reconstructs a tagged path by zipping each actual
token with its stored tag. A generated ledger has exactly
the right length and carries the [reverse requirement](ZstdOffsetPreimage.md)
of that path. For valid expansions the current position
is the block length minus the decoded suffix length,
and the amount plus sixteen equals the actual variable
and header payments settled so far.

At the root, a successful [closure](ZstdChoiceOffers.md)
ensures the forward repeat run exists from the specified
initial triple. The reported charge is exactly the
[scaled section price](ZstdChoiceLedger.md). This is the
soundness direction. Completeness still requires exposing
a legal transition at every earlier row for any legal
forward spelling.

## Nonempty can still mean unavailable

[YResultStudy](../YResultStudy.lean) checks each generated symbolic assignment across
4,811 paths of binary inputs through nine bytes. All
22,415 internal records satisfy their invariants. At
the default initial repeats 15,208 do not close. The
remaining 7,207 ledgers agree with the independent
serializer. Reproduce [YResult](Data/YResult.csv) with `lake exe YResultStudy | cmp - Research/Data/YResult.csv`.

This rejection rate motivates recognizing more impossible
demands earlier. Rejecting solely because an intermediate
state requires a different starting triple remains unsafe.
