# Synthesize lane schedules under three budgets

## Choose the first width and solve the remainder

Let d be remaining rounds, k the maximum simultaneous
probes and m the remaining total work. For d positive
choose a width w in 0 through min(k,m). A zero-width
round lets a shorter schedule be represented without extra
work. The best tail at d−1 and m−w receives the capacity
factor w+1. Take the maximum product. At zero rounds the
only distinguishable capacity is one.

[ProbeSynthesis](../RCompress/Formats/Zstd/Joint/ProbeSynthesis.lean) builds one array per layer for budgets through M,
choosing the earliest smaller width in a capacity tie.
Induction proves feasibility and optimality against all
fixed [mixed-radix schedules](ZstdParallelAddress.md).
Keeping the winning list enables direct execution. The
total number of compared alternatives is at most
d(M+1)(min(k,M)+1). This implementation recomputes products
over up to d entries. Caching the product beside each
winning tail would remove that extra factor in arithmetic
calls under a unit-cost model. The witness tails can share
list structure across layers.

## Brute-force qualification

[ZRoundStudy](../ZRoundStudy.lean) materializes 48,578 schedules across six lane caps
and six depths, then filters each pool under thirteen work
budgets. All 468 optima agree. At seven lanes and two
rounds, budgets eight and twelve give capacities 25 and
49 respectively. Reproduce [ZRound](Data/ZRound.csv) with `lake exe ZRoundStudy | cmp - Research/Data/ZRound.csv`. No timing
or uniform latency for vector reductions is assumed.
