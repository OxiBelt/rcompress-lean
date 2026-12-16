# Prove a least uniform radius for supported sizes

Enumerate 1 through 258, filter by the
[exact availability test](DeflateLearnedEnabled.md) and take the
maximum, starting at zero. [LearnedHorizon](../RCompress/Formats/Deflate/Learned/LearnedHorizon.lean) proves a universal property.
A proposed radius is sufficient exactly when every possible token
size is at most that radius. If the positive maximum were absent
then the next smaller radius would suffice, a contradiction.

At a graph position use the minimum of this radius and source
length. A disabled edge cannot contribute. Enabled edges have
positive age and fit both bounds. The leastness result concerns
the maximum token size in the codebook and cap abstraction. It is
not a lower bound on storage across arbitrary scheduling algorithms
or even the tightest radius for a particular graph.

[JExtentStudy](../JExtentStudy.lean) checks the bound on all eligible edges of sixteen zeros
following sixteen zeros, and compares the maximum with the last
element of the increasing list. Reproduce [JExtent](Data/JExtent.csv) with `lake exe JExtentStudy | cmp - Research/Data/JExtent.csv`.
A model with no enabled token has radius zero. The terminal row
is handled independently of this calculation.
