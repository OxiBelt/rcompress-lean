# One workload from source to Pareto witnesses

## Entry point

`Work` in [DirectSearch](../RCompress/Algorithms/Waves/DirectSearch.lean) fixes a source, preset, format limits, bucket
count, visit depth, physical width and history allowance.
Take the smaller of the format window and allowance for both
the [match graph](DirectHistoryGraph.md) and replay. The
ordinary solver uses the default ring horizon. `measured`
computes the shortest full age range first. Both methods
give the same answer including tag and path choices.

`valid` proves complete coverage of the requested indexed
graph. `full` permits the stronger comparison against every
legal expansion whenever the minimum length is at least three
and depth covers the effective window. `complete` identifies
those prices with the [full product oracle](DirectOracle.md).
Every result has a direct execution plan, and `replay` bounds
actual distance demand. A coding relation can exclude legal
parses or refuse every code. Universality is over admitted
codes. The width must be positive.

## Why cardinality is a misleading quality measure

[PAPIStudy](../PAPIStudy.lean) uses a two-state synthetic tariff. Across 224 workloads
the complete search gives 257 prices. A depth-one baseline
gives 261 but misses five global prices in three settings.
A point efficient only in a restricted space can disappear
when a better competitor becomes available. The experiment
checks dominance coverage of every shallow point and replays
all full witnesses. On 140 short settings, it checks price
membership against 27,712 independent joint outcomes. Reproduce
[PAPI](Data/PAPI.csv) with `lake exe PAPIStudy | cmp - Research/Data/PAPI.csv`. The full and measured-horizon arrays are
compared directly in every setting.
