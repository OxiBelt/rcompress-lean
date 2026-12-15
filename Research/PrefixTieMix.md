# Resolve slot-price ties with a bounded loss

Take n ≥ 2 positive weights, maximum depth b ≥ 1 and
n ≤ 2^b. Let p be the [first feasible integer price](PrefixBidSearch.md)
and M the largest weight. The deepest minimizing
widths at p use at most 2^b slots. Some capacity may
remain free.

## Algorithm

For p = 0 the two one-bit leaves already fill capacity.
Otherwise start from the depths at p. In symbol order
consider changing each depth to the one at p−1. The
[step theorem](PrefixBidDepth.md) says this saves
zero or one data bit per occurrence. Adopt the change
exactly when its additional slot requirement fits in
the current free capacity. Keep a running balance g.
One scan is enough after the price search.

[BidWitness](../RCompress/Spec/BidWitness.lean) sums
the augmented price inequality over corresponding
positive-frequency positions. Both candidate widths
minimize that price. Therefore the resulting lengths
still give the same lower certificate.
[BidMix](../RCompress/Algorithms/BidMix.lean) proves
the running accounting and a skipped-item guarantee.
The earlier integral price is infeasible in aggregate,
so some change was rejected. The final residual g
is smaller than the requested slots m of that change.
For its weight f,

```text
p g < p m = 2^b f ≤ 2^b M.
```

[MarginalLoss](../RCompress/Cost/MarginalLoss.lean)
handles both starting cases. [MixedPrefix](../RCompress/Cost/MixedPrefix.lean)
proves that relative to any feasible competitor B,
the resulting weighted cost W obeys

```text
2^b W ≤ 2^b B + p g
W ≤ B + floor(p g / 2^b) < B + M.
```

In particular p g below 2^b certifies optimality.
The depths are Kraft feasible. Some protocols require
a full tree and cannot directly use a result with
positive g.

## Experiment

Run `lake exe PMixStudy`. For weights 1 through 4,
two through seven leaves and caps 1 through 5, compare
the result with [package-merge](PackageMerge.md).
The [65,872 cases](Data/PMix.csv) gave 53,082 exact
prices. Every one of those had a successful integral
certificate. Spare mass remained in 12,790 cases.
The observed maximum loss was two bits. This limited
grid gives no guarantee for larger weights.

Reversing the order and restoring correspondence to
the original symbols changed 42,188 width vectors.
Only 4,648 of those reversals changed the price.
An implementation that needs deterministic bytes
should specify symbol order. Preserving price alone
does not preserve bytes or header length.

In addition to the bisection, the pass needs the
current price, one residual, the frequency and the
two successive candidate depths per position.
These depths can be generated on demand. The list
reference constructs the result recursively. It
does not establish constant stack usage.
