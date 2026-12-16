# Only the proposed replacement’s rises matter

## Exploit direction

Write a fee as a constant plus nonnegative charges triggered
at thresholds. For x to replace y, consider any continuation
count p. Either x's fee has not changed since the origin or
it last rose at a positive shift q ≤ p. Replacing p by q
(or zero) leaves the left fee unchanged and can only reduce
the right fee. That is the harder comparison. Only x's next
rises within the admitted horizon are needed.

[HeaderHorizons](../RCompress/Formats/Zstd/Joint/HeaderHorizons.lean) proves this without an order or uniqueness assumption
on the rise list. It verifies the literal and sequence
[header formulas](ZstdHeaderDistinction.md) independently
of this representation. In bits, the literal stair starts
at eight and adds eight at 32 and 4,096. The one-symbol case
also adds eight at the first byte. The sequence stair starts
at eight and rises by 33, eight and eight at counts one, 128
and 32,512. Both trial lists have at most four points with
the origin, including any zero-height entry.

## Reference controls

[ZHeaderRiseStudy](../ZHeaderRiseStudy.lean) arranges equality at count zero by compensating the
opposing current price. Every failure is consequently missed
by a current-price test. Ten starting counts per side, three
meters and seven horizons give 2,100 decisions with 612 such
failures. The potential full scan uses 11,033,400 slots
versus 3,420 one-sided slots, before early exits.
Reproduce [ZHeaderRise](Data/ZHeaderRise.csv) with `lake exe ZHeaderRiseStudy | cmp - Research/Data/ZHeaderRise.csv`. A future implementation can
keep the three thresholds in fixed fields and branch on a
positive in-horizon shift. A nonmonotone fee or a discount
with a negative rise needs a different proof.
