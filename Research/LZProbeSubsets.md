# Enumerate unique remaining sets

Recurse once on the tail. Append a second copy of that list of
subsets with the head prepended to each element. [ProbeSubsets](../RCompress/Algorithms/Waves/ProbeSubsets.lean) proves
membership by separating sublists that use the head from those
that omit it. With distinct keys the two classes cannot overlap,
so there is a unique state for each remaining set.

The initial full list has a canonical order. Erasing any key from
a canonical subsequence leaves another canonical subsequence.
The optimized permutation itself can differ from that order.
The order here serves only as the stable state key.

[JSubsetsStudy](../JSubsetsStudy.lean) groups all generated subsets by size and counts potential
transitions separately from retained answers. Reproduce [JSubsets](Data/JSubsets.csv)
with `lake exe JSubsetsStudy | cmp - Research/Data/JSubsets.csv`. Materializing the complete list of state keys already
uses exponential space. Two rolling answer layers alone do not
describe all memory used by this implementation.
