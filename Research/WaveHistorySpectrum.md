# All width classes can change an optimal fee

## A closed form with witnesses

Take a single isolated copy, mode (w,r) with w positive and a
history cap c at least d. Define

    D = d floor(c/d)
    B = min(w, 2ʳ D)
    P = ceil(n/B).

The [uniform schedule theorem](WaveUniformCeiling.md) bounds every
issue by B and permits all positive lengths through B. [HistorySpectrum](../RCompress/Algorithms/Waves/HistorySpectrum.lean)
applies the existing scalar capacity lemma to the lane counts,
then fills complete issues followed by a possible residual. The
result is an actual ordered mode sequence for the true addresses.
`one` proves the cost decision directly against the existential
independent family. Compute P in constant arithmetic work with
unbounded integer operations as units. Materializing the plan
still needs P tasks.

## A tight family for price changes

Take d = 1 and r = 0. On caps k in [1,w], P(k) = ⌈n/k⌉.
When n ≥ k(k+1), q = P(k) is at least k+1. Thus

    n ≤ qk ≤ (q−1)(k+1).

So P(k+1) < P(k). For n ≥ w(w−1) the decrease is strict at
every step. `separate` picks a fee budget distinguishing any two
caps in that interval. This makes the [width bound](WaveHistoryBreakpoints.md)
sharp even for a scalar optimum. Every point trades a larger
history for fewer issues. The sufficient length need not be
the shortest witness.

## Checks and limits

[WCurveStudy](../WCurveStudy.lean) varies ten widths, four depths and five distances.
It compares the formula to the rolling estimator and replays
the generated issues on minimal initial histories. All 4,320
comparisons agree, including 437 strict records with the first
observation counted. 20,319 tasks are replayed. A separate
distance-one witness has w different prices at each tested w.
Reproduce [WCurve](Data/WCurve.csv) with `lake exe WCurveStudy | cmp - Research/Data/WCurve.csv`. The cost ignores setup, address
generation and transfer volume, and the match is isolated.
