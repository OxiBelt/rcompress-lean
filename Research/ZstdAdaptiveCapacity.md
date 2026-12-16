# How much a complete mask can tell the next round

## Do full masks reveal more than counts?

Model an unknown region number g. A lane asks whether its
chosen threshold k is at most g. A node can send any list
of such queries. Its entire ordered answer mask selects
the next node. The list may be unsorted or contain repeated
indices. The next list need not have the same width.

[AdaptiveCapacity](../RCompress/Formats/Zstd/Joint/AdaptiveCapacity.lean) proves a count reconstruction rule. If k was among the
queries, the number of successes at a smaller target g<k is
strictly smaller than at k itself. The queried k supplies
a witness. For g≥k the count cannot decrease. Thus one
count determines every answer bit at a known node.

Generate candidate leaves recursively using only the m+1
possible counts at a node with m probes. This can include
impossible responses. Every actual answer is included, so
a tree distinguishing N regions needs at least N such leaves.
The construction is an upper bound for a decision-tree
proof, not the runtime algorithm.

## Controls

[ZFanStudy](../ZFanStudy.lean) probes 37 targets with eight lists, checking whole
mask recovery and membership of each adaptive result in the
leaf cover. The reversed list of 36 distinct interior
thresholds realizes all 37 masks. The 36-lane repeated list
gives only eleven. Reproduce [ZFan](Data/ZFan.csv) with `lake exe ZFanStudy | cmp - Research/Data/ZFan.csv`.

This addresses the same indexed-boundary primitives as
[parallel address search](ZstdParallelAddress.md). A direct
inverse formula using the raw descriptor bits need not
respect this comparison-tree bound.
