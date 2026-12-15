# Recovering discounts from wrapped prices

## Key inequality

Let D(t) be the minimum schedule price for the first t operations.
At endpoint t+1 choose a feasible mode m with earliest predecessor
i. By prefix monotonicity and feasibility of extending an optimal
predecessor,

    D(i) ≤ D(t) ≤ D(t+1) ≤ D(i) + fee(m).

The discount D(t)−D(i) is between zero and fee(m) inclusive,
independent of the source length and the age of i. Thus when
fee(m) < M the two residues modulo M recover the exact difference.
The increment quoted by this candidate is

    fee(m) − ((D(t) mod M − D(i) mod M) mod M).

Adding D(t) back recovers the original candidate price.
[NormalizedPrices](../RCompress/Algorithms/Waves/NormalizedPrices.lean) proves this with natural numbers and with wrapping
`BitVec` subtraction. The equations concern genuine feasible
prefixes, so a missing answer is never mistaken for a zero cost.

## Rejected modulus

The modulus must exceed the inclusive endpoint. Under a width-two
direct mode of fee four, two literals cost four, as does the first
literal alone. The second issue decision sees the empty prefix
at price zero. Two-bit residues both read zero and report an
increment of four. Three bits recover the required zero increment.
`wrapExample` proves this on the actual dynamic program. The
general `needed` equivalence concerns all numerical pairs with
a stated difference limit. A particular workload could require
fewer bits.

## Checks and implementation

[WNormStudy](../WNormStudy.lean) varies depths, lengths, and fee scales. Every quoted
increment recovers the true candidate, including 36,578 comparisons
for which the recent residue is numerically smaller. Reproduce
[WNorm](Data/WNorm.csv) with `lake exe WNormStudy | cmp - Research/Data/WNorm.csv`. A port can use wrapping subtraction in an
unsigned word or an explicit mask. Count a width-zero special
case for free modes. This storage argument does not discard
the final price. Track the emitted increments or accumulate
them in an independently sized output.
