# Additive coding costs in the joint search

## Stateless specialization

Provide a nonnegative charge f(t) for each token and a constant
overhead e. There is a single coding state and a single tag at
each edge. The closed price is the [Bellman sum](../RCompress/Spec/Bellman.lean)
of token charges plus e. [FixedTariff](../RCompress/Algorithms/Waves/FixedTariff.lean) proves the unique derivation
and `projection` identifies both coordinates of every returned
label. The second is the whole-token direct count. `full`
proves coverage against any legal parse within the effective
history and `possible` supplies nonemptiness from all literals.

A genuine wire reduction still requires proving that its bit
length is that sum and that its serializer accepts the chosen
witnesses. A format with state-dependent coding cannot silently
replace such dependencies by this specialization. Keep final
rounding separate from exact additive bit pricing.

## Controls

[PFlatStudy](../PFlatStudy.lean) uses a synthetic additive tariff with literal parity and
logarithmic length and distance charges, plus ten overhead
units. It enumerates all admissible parses of short sources
under seven ceilings and six widths. Each price uses actual
task-log length in the reference. In all 294 workloads the
13,044 reference prices agree after projection. The workload
frontiers total 428 points and 65 workloads have several.
Reproduce [PFlat](Data/PFlat.csv) with `lake exe PFlatStudy | cmp - Research/Data/PFlat.csv`.
