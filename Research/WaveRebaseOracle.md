# Joint operand and issue oracle

## Two independent choices

[RebaseOracle](../RCompress/Algorithms/Waves/RebaseOracle.lean) takes a Cartesian product across copy lanes and concatenates
the resulting word choices across tokens. `fill_iff`, `words_iff`
and `all_iff` establish exact membership. Each program then goes to
the [partition oracle](WaveOracle.md), which tries prefixes using
the actual lane substitution test. Neither generator needs the
maximal rule, a prefix maximum nor a weighted recurrence.
`optimum_spec` certifies the whole-list minimum, including an empty
menu, an empty parse or a history limit that excludes every program.

The lists intentionally retain repeated schedules attached to
different programs. `reduced` identifies their union with the
representative language when the input is valid and the limit
suffices. There is no equality of multiplicities.

## A rejected shortcut

Start with a single byte 65 in history and copy four bytes at
distance 1 with limit 3. Both distance vectors

    1 1 3 1
    1 1 3 2

produce four bytes 65. In the first, the last two hops from
position 4 visit 3, then the initial history. In the second they
visit 2, then 1, which is still inside the wave. A single width-four
issue with one substitution stage succeeds only on the first.
`reversal` checks this in the kernel. A heuristic that independently
increases a lane's distance may therefore lose a schedule even
inside this tightly restricted family. The simultaneous rule in
[the reduction](WaveRebaseOptimum.md) avoids that problem.

## Checks and use

[WListStudy](../WListStudy.lean) replays every rival plan on the representative, verifies
membership of that representative, and compares the full issue and
stage frontier and a separate weighted optimum. Reproduce [WList](Data/WList.csv)
with `lake exe WListStudy | cmp - Research/Data/WList.csv`. The 69 controls cover zero output, literals, mixed
periods and up to six consecutive unit-distance bytes. There are
14 infeasible controls. The other 55 give 2,521 programs,
786,458 pairs, 11,462 representative schedules and 82 surviving
prices across separate frontiers. At length and cap six the 720
programs have 256,847 pairs against 476 representative schedules.

Keep this oracle for small differential tests. Both Cartesian
products and the list of all partitions can grow rapidly. Use
the representative with a cost scan for longer inputs.
