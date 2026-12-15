# Periodic distance replacement preserves every wave plan

## Why local reasoning is sufficient

Inside a match, let q be the number of extra initial steps
chosen by the [periodic rule](WavePeriodicRemap.md). All q
steps stay inside the original same-distance run, even if the
next step exits it. Thus the new immediate predecessor equals
q+1 old predecessors. The argument uses the original zero-based
position inside the match, independent of the current issue
boundary.

[ShortcutEquivalence](../RCompress/Algorithms/Waves/ShortcutEquivalence.lean) proves this at an arbitrary position with an arbitrary
preceding and following program. `shortens` then gives the
[whole-program shortcut relation](WaveAncestorShortcuts.md).
The two parts of the proof yield the original bytes and
preserve every valid schedule. `cheaper` connects the result
to the optimized weighted planner. `correct` applies the
checked reader, respecting the configured window and output
budget. No re-encoding of source bits is required.

## Experiment

[WEquivStudy](../WEquivStudy.lean) generates sixteen source sequences for each of four
physical widths, eleven distance allowances and three group
counts. For each input it executes the original optimal schedule
on the new trace, recomputes the new optimum, and checks exact
and one-short credit. Under fee 2+3r the 2,112 cases include
1,342 strict reductions. At width 32 with eleven groups and
allowance 64, all sixteen fixtures improve. Reproduce [WEquiv](Data/WEquiv.csv)
with `lake exe WEquivStudy | cmp - Research/Data/WEquiv.csv`.

These are changes in charged issue fees. The new distance can
increase actual history demand, change cache locality or require
additional address generation. The apparent benefit can disappear
under those costs. Retain an original path and measure the
tradeoff per input. A higher ceiling can change addresses even
when the number of modified lanes stays the same.
