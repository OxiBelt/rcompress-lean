# A streaming estimator with bounded residue cells

## Differential estimator

The [discount identity](WaveNormalizedPrices.md) gives a bounded
representation of price **history**. At each endpoint, compare the
residue of the latest price with the residue stored at each proposed
age. Subtract the recovered discount from that mode's fee. Select
the minimum increment, add it to the current word with wrap, then
push the new residue. Compute all proposals before overwriting the
oldest value.

[PriceCells](../RCompress/Algorithms/Waves/PriceCells.lean) uses a ring of width-indexed bit vectors. For F the largest
fee attached to a positive-width mode, the word has bit length
floor(log2 F)+1 if F is positive, and zero otherwise. `selected`
proves this is the least width satisfying the per-fee condition.
It is not a universal lower bound for encodings exploiting
dependencies between prices. An empty menu or all-zero widths
are treated as infeasible for nonempty inputs.

`shifted` reconstructs the entire list of absolute proposals
after adding back the old price. `update` and `prefixState`
prove the register invariant. `exact` proves the estimator
recovers the unrestricted optimum for any legal operation
stream. `bounded` constrains even the emitted increment. The
running total in the example consumer is a separate natural
number. A bounded producer may instead emit the increments
to a caller that accumulates them with its own overflow policy.

## Evidence and costs

[WBitsStudy](../WBitsStudy.lean) checks 200 configurations. In the 16,384-byte mixed
example with fee scale 31 it recovers 72,571 with sixteen
eight-bit historical cells. In the corresponding dyadic
example it recovers 53,971 with 32 eight-bit cells. Both
examples also carry one current word. Exclude incomplete
fallback answers when the menu is infeasible. Reproduce
[WBits](Data/WBits.csv) with `lake exe WBitsStudy | cmp - Research/Data/WBits.csv`.

A native implementation needs fixed parameters per prepared
menu, explicit reduced-width wrapping, and the separate
[boundary memory](WaveCompactRings.md). The bit payload is
logical. Runtime object representation and alignment can be
larger. This mode has no traceback. Preserve full prefix
records or another reconstruction strategy if an actual
execution plan is needed.
