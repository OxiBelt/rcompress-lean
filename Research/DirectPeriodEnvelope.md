# A tight one-copy optimism bound

## Two comparisons, one invariant

The [steady capacity](DirectPeriodJump.md) K is at least as
large as every true capacity. Thus the uniform jump starts
optimistically in the carry order. For an upper bound compare
the real stream with the same stream forcibly opening an
issue on its first byte. After that first byte the steady
capacity rule is exact. This forced state is no worse than
the optimistic state with one extra issue charged. The empty
copy is immediate.

[PeriodEnvelope](../RCompress/Algorithms/Waves/PeriodEnvelope.lean) proves both inequalities on full carries, then applies
[continuation monotonicity](DirectOrder.md) and commutation
of an extra charge to transport the sandwich across any
common suffix. This can provide a cheap lower bound when
discarding a candidate with a known margin. It is a statement
about **one** optimistic replacement. Multiple substitutions
need an accumulated error argument.

## Failure and recovery

At width four and occupancy one, use distance one and cap
four. A three-byte copy incurs one more issue than the
uniform guess. A four-byte copy gets equal issue counts
but leaves occupancies four and one respectively. A following
literal exposes the missing issue. `gap` verifies all three
observations.

[DEnvelopeStudy](../DEnvelopeStudy.lean) tests all literal continuation lengths through w
on a grid of widths and incoming carries. There are 449,264
paired scenarios, with the same prefix repeated for each
suffix. In 55,947 the count difference only becomes visible
after continuation. In 93,786 the immediate difference vanishes.
Reproduce [DEnvelope](Data/DEnvelope.csv) with `lake exe DEnvelopeStudy | cmp - Research/Data/DEnvelope.csv`. The scalar witness and the
suffix theorem are independent of this selected grid.
