# From a slot price to independent depths

The [prefix lower bound](PrefixSlotPrice.md) used
selected trial depths as certificates. Reverse the
construction. For a positive frequency f, depth cap b
of at least one and integer slot price p, minimize

```text
2^b × f × d + p × 2^(b−d),     1 ≤ d ≤ b.
```

Scaling the data price by 2^b places the relevant
breakpoints at integers. To shorten depth j to j−1
pay 2^(b−j) additional slots for a saving of f bits.
Their ratio, scaled as above, is f × 2^j. The change
is beneficial as long as that ratio exceeds the price.
At equality keep the deeper option initially.

[SlotDepth](../RCompress/Prefix/SlotDepth.lean)
proves an exact integer formula. With the convention
log2(0) = 0, use

```text
max(1, min(b, floor(log2(floor(p/f)))))
```

In particular for j ≥ 2, the result is at least j
exactly when j ≤ b and f × 2^j ≤ p.
[PriceInterval](../RCompress/Prefix/PriceInterval.lean)
proves this choice minimizes the scaled charge.
It stays optimal at p+1 even if the chosen depth
there changes. [StepCrossing](../RCompress/Prefix/StepCrossing.lean)
proves any such change is exactly one level.
The freed slots times p+1 equal 2^b × f.
This exact tie permits exchanges with no change
in the certified objective.

[SlotProbes](../RCompress/Cost/SlotProbes.lean)
proves total slot demand is nonincreasing in p and
additive under concatenating partitions of the histogram.
At p = 0 every symbol chooses one bit. At 2^b times
the largest frequency every symbol chooses depth b.
The target of 2^b slots lies between these totals
for two through 2^b active symbols. The individual
results at intermediate prices may not fit a tree.
A later search and completion pass have to address this.

## Probes and implementation notes

`lake exe PThresholdStudy` tests depth caps 1 through
15 and frequencies 1 through 32. At zero, every level
price and its two neighbors, compare with an exhaustive
scan of widths. The [11,986 probes](Data/PThreshold.csv)
gave 3,360 ties with two minimizers. There were 3,360
observed one-step changes. Check each crossing's
exact released mass separately.

The integer quotient and logarithm form the scalar
reference. Instead of materializing a sorted list of
all shortening moves, compute one depth per symbol
at a shared price and reduce slot counts. Parallel
partitions have no cross-dependencies before that
reduction. Account for the cost of quotient, logarithm,
shift and reduction on every price probe. A fixed-width
implementation needs to represent the scaled upper
price and any certificate products exactly.
