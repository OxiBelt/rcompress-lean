# Certified minimax setup assignment

## Select only after retaining both objectives

If the common run price is unknown in [L,H], one optional
criterion is the smallest possible worst-case loss against a
price-aware dispatcher. Compute the [endpoint frontier](WaveSetupPareto.md)
and minimize the larger coordinate. `realizes`, `minimax` and
`meets` in [SetupRobust](../RCompress/Algorithms/Waves/SetupRobust.lean) establish feasibility and optimality against
all fixed per-copy assignments. This criterion is separate from
the stored two-dimensional antichain.

The proof uses the [endpoint theorem](WaveSetupEnvelope.md).
For the converse, any rival with a certified bound has two
endpoint losses below that bound and thus has a dominating
survivor. The selected peak is no larger. `across` also proves
that ordered endpoint costs imply ordered costs at **every**
intermediate fee, because the difference between fixed
assignments has a constant slope. A zero-width price interval
is included. Do not call the guarantee theorem with L > H.

## Evidence

[WGuardStudy](../WGuardStudy.lean) enumerates masks on five input families and five caps,
for all 45 selected intervals. Each stored robust assignment
is bound back to a command tape and checked for exact operand
generation. The oracle checks every rate for the returned
guarantee and every mask for pointwise coverage by one
survivor. There are 24,525 such mask checks and 2,581 survivors
in total. The minimax result strictly improves the midpoint
policy on 207 of 1,125 intervals. Reproduce [WGuard](Data/WGuard.csv) with `lake exe WGuardStudy | cmp - Research/Data/WGuard.csv`.

The objective prices only address setup. Copy-specific uncertainty,
adaptive observation of the actual rate and correlations with
other pipeline costs require different decision models.
