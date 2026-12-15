# What a schedule cost must preserve

## Contract

Give a price space, a partial order, an initial price and a state
transition for each mode. The transition must be monotone with
respect to its input and cannot lower the old price. No additive
inverse, total order, commutativity or scalar weights are needed.
For instance a mode can increment total work and update a maximum
of nominal temporary storage. It must use the same transition
regardless of the active lane count.

[WaveOrder](../RCompress/Algorithms/Waves/WaveOrder.lean) proves that a prefix of the sequence of modes cannot
cost more than the entire sequence. A last-mode replacement uses
the [prefix construction](WavePrefix.md) and then monotonicity of
that mode. Its conclusion is a weakly dominating *actual schedule*
with the earliest legal predecessor. With a partial order a
transition can turn a strict advantage into a tie. Preserve that
distinction when choosing representatives.

## A rejected generalization

A single width-two, zero-stage mode can issue two literal bytes
together. The earliest final start is zero. If price is the sum
of squared **active** lane counts, one issue costs four and two
singleton issues cost two. `WidthExample.failure` checks both
schedules, the earliest start and the strict reversal. The same
mode charged by its **nominal** width has different behavior.
Do not silently substitute active-lane work in this recurrence.

## Filtering

For an incoming candidate, discard it if an old price is no larger.
Otherwise remove everything it covers and insert it. `trimmed`
and `unique` establish subset, coverage and incomparability.
This stores one representative per price. It can perform quadratic
comparisons. No general constant bound on the resulting frontier is
assumed.

[WOrderStudy](../WOrderStudy.lean) compares four label patterns at eight sizes to direct
all-pairs dominance. The opposing coordinate pattern retains all
256 distinct points while 256 equal prices yield just one.
Reproduce [WOrder](Data/WOrder.csv) with `lake exe WOrderStudy | cmp - Research/Data/WOrder.csv`. Keep the trace for the chosen
representative and record alternative tie policies separately.
