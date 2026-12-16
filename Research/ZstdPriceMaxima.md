# The worst independent triple is executable

## Factorization with a witness

Combine the three [separately attained maxima](ZstdPriceFactors.md)
for literal count, match count and pending length. Add the
result to the first ledger's committed amount and compare with
the second. The test is exact for the [box relation](ZstdPriceContext.md)
because every choice from the three intervals is allowed
together. In particular the three attaining arguments form
one valid box point. [PriceMaxima](../RCompress/Formats/Zstd/Joint/PriceMaxima.lean) proves the equivalence and, for a
failed comparison with matching status, the strict failure
at those specific arguments.

## How conservative is independence?

[ZCornersStudy](../ZCornersStudy.lean) checks all 1,876 ordered pairs from the small control
against the full direct test. There are 851 successes, 244
status mismatches and 781 price failures. It also tries a
stricter experimental condition. For zero incoming copies
require l=p=i. Otherwise require p<l and l+3c ≤ i. These allow
room for at least one literal before the first incoming copy.

659 reported corners violate this narrower condition.
That alone does not justify removing the failure. Searching
the whole restricted grid accepts only 67 additional pairs.
Reproduce [ZCorners](Data/ZCorners.csv) with `lake exe ZCornersStudy | cmp - Research/Data/ZCorners.csv`. Applying the refinement inside
the parser will require an invariant for the narrower domain,
especially at the first token and at empty history.
