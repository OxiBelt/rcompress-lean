# Changing distances without losing schedules

## What survives a shortcut

For every one-based lane i require the new immediate predecessor
to equal a positive iterate of the old predecessor at i. The number
of skipped steps may vary arbitrarily with i. Both programs must
have equal length. [AncestorShortcuts](../RCompress/Algorithms/Waves/AncestorShortcuts.lean) proves by induction that every k-step
walk in the new program agrees with an old walk of length at
least k. Since older ancestors cannot move forward, the
[earliest start](WaveLimits.md) of each permitted mode cannot
increase. The relation is transitive.

The result extends to any complete issue schedule, with all
positions and modes unchanged. Thus a weighted optimum cannot
increase and the old [Pareto frontier](WaveFrontier.md) is
weakly covered. The statement does not charge added work to
compute the new addresses. Also a terminal index by itself
does not identify the original byte. The byte transformation
must be justified independently.

## An invalid shortcut

The kernel checks two programs. Start with literal 65, distance
one, literal 65 and distance one. Replace the last distance
by two. Both outputs are four copies of 65. In the old graph
the last lane points directly to the third literal. In the
new graph it points to the second position, which still needs
the first. One stage can no longer serve all four bytes from
the same snapshot. The earliest start moves from zero to one.

[WShortStudy](../WShortStudy.lean) exhausts feasible words through six operations over a
constant-valued alphabet with a one-byte preset, short distances
and literals. It replaces one distance at a time by every larger
available one. At length six there are 448 losses among 12,032
changes. The experiment checks every affected endpoint under
three depths. The restriction to a constant byte makes all
replacement outputs equal. Reproduce [WShort](Data/WShort.csv) with `lake exe WShortStudy | cmp - Research/Data/WShort.csv`.

Use the criterion before changing a wave planner's edges.
Increasing distance indiscriminately is valid for some direct
issue comparisons but does not preserve multistage forwarding.
