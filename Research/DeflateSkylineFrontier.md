# Recover the full learned distance frontier

Two representatives in the sorted bank cannot dominate each
other in both directions unless they are identical. Equal
coordinates imply equal keys and the keys are strictly increasing.
The ordinary insertion frontier therefore supplies a winner
covering any chosen bank point.

[SkylineFrontier](../RCompress/Formats/Deflate/Learned/SkylineFrontier.lean) uses the exact directional survivor equivalence and transitive
bank coverage. It also proves separation by contradiction from
the distinct keys and winner predicate. The theorem applies
to the distance order at positive width. Its physical use is
subject to the [history condition](DeflateLearnedReplace.md).

[JExactFrontStudy](../JExactFrontStudy.lean) checks both the replacement coordinates and a covering
witness for every live distance. Reproduce [JExactFront](Data/JExactFront.csv) with `lake exe JExactFrontStudy | cmp - Research/Data/JExactFront.csv`.
Do not assume tie-identical token ordering relative to the original
graph. Use the following parallel equivalence when comparing
optimized implementations with one another.
