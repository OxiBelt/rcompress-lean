# An exhaustive oracle for weighted issues

## Independent enumeration

[WaveOracle](../RCompress/Algorithms/Waves/WaveOracle.lean) tries every mode and every positive first width within
the remaining operation count. It executes the descriptor
substitutions on that slice, even though the
[boundary theorem](WaveLimits.md) offers a faster test. For
each passing choice it recursively tries the suffix. Fuel equal
to the length of the operation list suffices because every issue
consumes at least one byte. Only the empty issue sequence covers
an empty input.

`plans` identifies membership with the [partition relation](WaveExecution.md).
`solvedByOracle` reports the complete dichotomy for a supplied
fee per issued mode. Failure means no schedule. An answer is a
legal schedule of minimum total fee. This is an optimization on
the operation trace. Input validity is an independent premise
for byte-level replay and is enforced by the complete reader.

With m modes the unfiltered count for a positive length n is
m times (m+1)^(n−1). Choose the first mode, then continue or
begin a new mode at each later position. Capacity and dependency
checks may delete most of the choices. Restrict the oracle to
short fixtures. The executable uses explicit lists and materializes
all passing answers. Duplicate modes can repeat witnesses.

## Checks

[WOracleStudy](../WOracleStudy.lean) exhausts one literal and distances one and three through
five operations, with a three-byte preset. The menus are empty,
zero-width only, a width-four direct gather, and a mix of widths
two, four and five with stage budgets zero, one and three.
The example fee is two plus the stage count.

Every enumerated plan is replayed and compared with the selected
minimum. The 1,456 cases include 327 with multiple equally
priced solutions. A selected mixed plan does not imply every
minimum is mixed. Reproduce [WOracle](Data/WOracle.csv) with `lake exe WOracleStudy | cmp - Research/Data/WOracle.csv`.
