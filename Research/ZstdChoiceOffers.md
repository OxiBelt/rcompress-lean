# Offer all viable offset tags in reverse

## Avoid testing the initial triple too soon

Offer the single zero tag for a literal. For a copy at d
try values one, two, three and d+3. Apply the [combined
transition](ZstdChoiceMachine.md) to each. Discard only
impossible history requirements. A nonempty constraint
can still be incompatible with the initial triple. That
test belongs at the complete-path boundary.

[ChoiceOffers](../RCompress/Formats/Zstd/Reverse/ChoiceOffers.lean) proves an exact description of each offered state,
tag and payment, a four-way upper bound and coverage of
every extension admitting a concrete history. Termination
checks the specified initial repeats with no preceding
literals. An absent closing price is a rejection. This
keeps contradiction separate from ordinary zero cost.

## Local coverage

[YOffersStudy](../YOffersStudy.lean) uses the complete four-distance requirement
catalog plus an impossible record and seven query distances
including 131,071. Distance zero denotes a literal in
the table. Of 11,194 attempted tags, 3,129 admit some
history, 126 admit the default initial triple at zero
literals and 132 after a literal. Reproduce [YOffers](Data/YOffers.csv)
with `lake exe YOffersStudy | cmp - Research/Data/YOffers.csv`. These ratios belong to a synthetic catalog,
not a real parser trace.
