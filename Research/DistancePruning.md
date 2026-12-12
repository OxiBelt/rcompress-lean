# Handoff · Pruning by copy rounds

## Question and answer

Can a parser discard most of the distances for a given match length
without sacrificing the best available size, decoder rounds or history?
**Yes, under ordered distance prices and a stateless continuation.** The
theorem is about the complete set of Pareto-optimal cost triples. It does
not preserve every optimal parse identity or tie order.

All identifiers below are in `RCompress.LZ` unless otherwise indicated.

## Two schedulers

Fix a positive distance d, length n and lane width w > 0. In a direct
wave of k consecutive bytes the last source index is k − 1 − d relative
to the current output position. It is already committed exactly when
k ≤ d. Thus the cap is v = min(d,w). In the indexed model the source of
output i is at history length minus d plus i mod d. This is the root
of the dependency chain, always in the original history (`origin_safe`).
Its cap is w.

`schedule` fills each wave up to the cap and masks the last. `Plan.minimal`
and `schedule_length` prove that ⌈n / cap⌉ is both necessary and sufficient
among consecutive-wave schedules with that cap. `direct_eq_scalar` and
`vector_eq_scalar` prove agreement with scalar replay. Periodic gather
never needs more rounds (`gather_rounds_le_direct`). Computing indices
and crossing a ring boundary can still make gather expensive. These are
abstract vectors. Width zero is normalized to scalar by the scheduler,
and is outside the cost comparisons.

## The parser transformation

For each legal length, consider distances in increasing order. Keep a
candidate only if its wave count Q(d) = ⌈n / min(d,w)⌉ is strictly lower
than every previously kept count. Start with n + 1.

1. `record_cover` supplies a kept distance no farther and no slower than
   each discarded one. Earlier records cannot become invalid when a later
   minimum is found.
2. Assume token bits are nondecreasing in distance at fixed length
   (`OrderedPrice`). Each substitution weakly improves local cost. The
   identical consumed prefix preserves history, suffix and all available
   subsequent choices.
3. `Pruning.path` lifts substitution over a complete path using monotone
   serial cost composition. `reduced_exact` proves frontier equality
   against all valid parses, without appealing to experiments.

The history component is maximum distance actually referenced. Other
resource objectives need their own monotonicity argument. Do not use this
result for a stateful table update, distance cache or code construction
unless continuation equivalence is proved.

### How many distances?

Records have distinct Q. At most w effective positive widths exist. Split
at an arbitrary r. There are at most r small widths. Larger widths produce
at most ⌊(n−1)/(r+1)⌋ + 1 distinct values of 1 + ⌊(n−1)/v⌋.
`wave_divisor_bound` proves this counting argument. For n ≤ 258,
r = 16 gives **at most min(w,32)** retained distances per legal length
(`thin_bound`). The bound is tight. `Experiments.thirty_two` proves 32
records occur with a constant 258-byte history and target at width 258.
It is a capacity bound for candidates, independent of the potentially
much larger number of cost labels carried through a parser.

### Fusing search and pruning

`probe` computes Q before checking a match. Skip equality when Q cannot
improve the current minimum. Stop once the minimum reaches ⌈n/w⌉.
`matchTest` compares the target prefix against a same-length slice of
history concatenated with the target. The `copy_slice` proof includes
overlap. `probe_exact` proves equality to the reference two-pass result.

For available distance count D, `probe_bounds` proves retained ≤ probes
≤ visits ≤ D. `run_probe_bound` limits probes on constant runs to
min(w,32) for legal lengths up to 258. `probe_miss_cost` proves all D
probes are performed if every candidate misses. The Lean model also
constructs a D-element list and traverses lists for slices. A future
implementation can replace the list with a counting loop, use a bounded
prefix comparator and carry the incumbent in a register. Charge every
visit, comparison, table build and emitted candidate in end-to-end
comparisons. No overall speedup follows from the probe count alone.

## Counterexamples

- `Experiments.nonmonotone_loss` gives a distance-two match costing ten
  bits versus eleven at distance one. The two have identical round counts
  at width one. Dropping distance two destroys a frontier point.
- `Experiments.stateful_loss` gives a toy repeat discount. With three
  initial zeros and input 0001001, a distance-three first copy makes the
  last offset reusable. The unrestricted optimum is 24 bits. The pruned
  optimum is 32. This example models the effect of state, independently
  of Zstandard's actual bitstream.
- With an indexed gather that always costs ⌈n/w⌉ rounds, the nearest
  match alone suffices under the other monotonicity assumptions. Reusing
  the direct-wave count to bill such a decoder would overcharge overlap.

## Experiment

Run `lake exe Discovery`. The first check compares 768 direct and
periodic schedules against scalar replay, including zero length, tails
and overlap. The next check compares the sets of attainable frontier
points using the same uniform 8/12 token price as the [oracle](Oracle.md).
Each row sums over 2,047 binary words. Do not mix frontiers across words.

| Width | Full paths | Retained paths | Frontier points |
|---:|---:|---:|---:|
| 1 | 14801 | 10199 | 4365 |
| 4 | 14801 | 13021 | 5037 |
| 8 | 14801 | 13031 | 5035 |
| 16 | 14801 | 13031 | 5035 |
| 32 | 14801 | 13031 | 5035 |
| 64 | 14801 | 13031 | 5035 |

The final table in the executable separates visits, equality probes and
retained edges. Here are the length-258 cases at width 64 with 512 previous
bytes. The near miss differs only in the last byte of the target.

| Workload | Visits | Probes | Retained |
|---|---:|---:|---:|
| Constant | 52 | 28 | 28 |
| Period seven | 56 | 53 | 8 |
| Near miss | 512 | 512 | 0 |
| No common prefix | 512 | 512 | 0 |
| Period 251 with two sources | 251 | 251 | 1 |

The two zero-hit rows have equal probe counts despite very different
prefix lengths. This motivates a separate comparison-work model and a
multi-length search sharing common-prefix information.
