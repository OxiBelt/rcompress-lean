# Account for unusable lanes inside a dependency chain

Give a carry with J issued groups and u used lanes the potential
Jw+u. A literal increases it by exactly one. Each permitted copy
increases issued groups by ten and resets u to one. The smallest
possible potential increase is therefore 10w+1−w, equal to ten
useful lanes plus nine times w−1.

[LearnedRunLanes](../RCompress/Formats/Deflate/Learned/LearnedRunLanes.lean) sums this relation by induction over the expansion.
The starting convention has used width w at zero cost and
the final carry has at most w used lanes. Cancel the common
width to obtain the bound. The bound specifically uses cap one
and the given two token types.

[JLongLanesStudy](../JLongLanesStudy.lean) separates the initial and final literal runs while
leaving the copies consecutive. Reproduce [JLongLanes](Data/JLongLanes.csv) with `lake exe JLongLanesStudy | cmp - Research/Data/JLongLanes.csv`.
The width-four miss suggests that grouping all copies together
cannot always fill the useful lanes.
