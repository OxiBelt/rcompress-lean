# Run generation fused with the price scan

## A representation change

[BandFolding](../RCompress/Algorithms/Waves/BandFolding.lean) takes an arbitrary state update for an individual operand.
Each generated distance run is consumed by a tail recursion
that repeatedly applies that update. A literal applies it once.
`word` proves equality on a single token, `fused` lifts the
result to the original flat program, and `packets` preserves
arbitrary splits, including empty packets. State crossing a
packet boundary is explicit.

The specialization seeds the existing depth and price rings.
`estimate_eq` includes empty input and menus with no usable
mode. `optimum` proves the oracle result after preflight.
The equality of folds also covers a total extension on
zero-distance commands. That extension has no wire validity
meaning. Never issue untrusted lengths before admission.

## What is saved

A probe no longer requires a byte-long operand list or a run
array. It still needs the scheduler state, the input tokens or
a way to replay them, a constant number of run counters and an
update per emitted byte. In the worst case the number of run
callbacks is also the number of bytes. The consumer is the
[rolling solver](WaveModeScan.md), so its own mode and history
bounds apply independently. The generic list proof is compatible
with carrying a fold over incremental token batches.

## Evidence

[WFoldRunStudy](../WFoldRunStudy.lean) checks 253 packet folds using an order-sensitive
accumulator, 440 price comparisons over 42,515 reference byte
positions and 220 short exact comparisons to every schedule.
286 estimates have a price, including valid zero-length work.
Reproduce [WFoldRun](Data/WFoldRun.csv) with `lake exe WFoldRunStudy | cmp - Research/Data/WFoldRun.csv`. The accumulator is an experimental
cross-check. The formal equality holds for arbitrary consumers.
