# An isolated match has uniform scheduling capacity

## Constant dependencies despite varying addresses

Take an isolated copy of length n and distance d > 0. For cap
c ≥ d let D = ⌊c/d⌋d. At one-based position j its maximal operand
is min(D,⌈j/d⌉d). The second argument is at least j. Consequently
its parent **relative to this match** is exactly (j−D)₊. This is
also the parent in a uniform list of distance D.

[UniformCeiling](../RCompress/Algorithms/Waves/UniformCeiling.lean) proves that the two programs shorten each other in the
dependency order. All schedules, including mixed modes and
arbitrary internal cuts, are therefore identical. A task of
mode (w,r) contributes any positive lane count up to
min(w,2ʳD). The lane counts must sum to n and modes must belong
to the menu. `exact` proves sufficiency as well as necessity by
splitting uniform lists. `rearrange` permits any permutation of
these tasks for legality. An order-sensitive metric may still
assign different prices.

## Two invalid optimizations

The uniform copy is a planning device. With history [65], cap 2
and distance 1, the actual copy can generate three bytes but a
uniform backreference of distance 2 cannot start. `noReplay`
checks this case. Also, adding a literal 65 before those three
bytes makes the uniform execution possible, yet changes the
partitions. Two width-two issues without substitution work on
the uniform model and fail on the true operands. `crossing`
checks that both scalar outputs agree in this second example.

Use the capacity formula for a wave confined to one copy.
Preserve exact incoming and outgoing dependencies when a wave
can span tokens. The projection onto parents forgets which
external bytes a terminal needs.

## Evidence

[WUniformStudy](../WUniformStudy.lean) enumerates all schedules of both streams over three
modes, lengths 0 through 5, distances 1 through 6 and nine
ceilings per pair. It reverses each of 54,405 plans and checks
real byte replay against periodic output. The uniform operands
themselves failed that byte test in 165 of 324 controls.
Reproduce [WUniform](Data/WUniform.csv) with `lake exe WUniformStudy | cmp - Research/Data/WUniform.csv`.
