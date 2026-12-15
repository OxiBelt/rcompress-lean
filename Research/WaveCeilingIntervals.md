# Minimum history for a whole scheduler view

## An exact intersection

A fixed valid parse determines the lengths of all of its words.
Consequently two clipped programs are equal precisely when the
corresponding words are equal. [CeilingIntervals](../RCompress/Algorithms/Waves/CeilingIntervals.lean) computes `band` by intersecting
the [per-copy intervals](WaveCeilingClasses.md). Literals impose no
restriction. The lower endpoint is a maximum, the exclusive upper
endpoint a minimum. This scan needs a pair of endpoints and
one visit per token in a streaming fold. The reference recursion
also consumes stack space proportional to the token count.

## Lower bound against noncanonical rewrites

Let c be the input ceiling, L the lower endpoint, and y the true
demand of a rival spelling. If y < L then some copy of distance d
has a higher key. Either y < d, contradicting the first lane, or
i = ⌊y/d⌋d is below both the copy length and the width limit.
Every admissible rival distance is a multiple of d no larger
than y, hence at most i. But the prescribed operand at lane i is
strictly larger, including after clipping. This proves `word_min`.

`least_iff` lifts that obstruction to the whole stream.
`adjust` tightens any program's bound to its actual demand.
`tight` proves that the maximal rule run at L has demand exactly L.
This is a logical address requirement. It does not include
descriptor or history-management storage. Width-zero controls
still have to preserve the mandatory distances and byte equation.

## Searching and replay

Any two caps in a band have identical legal schedules for menus of
width at most w. `preserve` uses this with the complete independent
family. The bound `limit` shows that max(original required history,
2w−2) suffices to reach the final band. It can still exceed the
format window, so keep the real ceiling in the decision procedure.
Use clipped labels only to plan. Execute the original distances
given by the maximal rule at the chosen key.

[WAxisStudy](../WAxisStudy.lean) includes empty, short mixed and long periodic cases at
twelve widths. Reproduce [WAxis](Data/WAxis.csv) with `lake exe WAxisStudy | cmp - Research/Data/WAxis.csv`. Across 2,412 caps
the experiment saw 295 classes and 1,839 strict reductions in
actual demand against the uncompressed choice of ceiling.
The largest reduction was 63 bytes on this grid. The short
oracle compared all 18,214 matching program occurrences.
No claim that every distinct view has a distinct optimal price
is needed.
