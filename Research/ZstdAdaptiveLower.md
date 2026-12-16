# An upper bound even for adaptive threshold trees

## Eliminate a possible loophole in an adaptive bound

An adaptive strategy may choose expensive children for
masks which are never realized. Bounding every syntactic
branch would exclude some legal algorithms under a worst
case over reachable inputs. [AdaptiveLower](../RCompress/Formats/Zstd/Joint/AdaptiveLower.lean) defines a path budget
for each actual target g. Trim a node to a fixed answer
if it exceeds the available depth, lanes or remaining work.
Every run satisfying the budget is preserved.

The [candidate leaf cover](ZstdAdaptiveCapacity.md) of the
trimmed tree is bounded inductively. A feasible first batch
of w queries has at most w+1 candidate masks. For each mask
the tail has the same remaining work and depth budgets.
The product bound is dominated by the [synthesis recurrence](ZstdProbeSynthesis.md).
Exact distinction of N targets therefore requires a fixed
schedule capacity of at least N.

## An unreachable branch

Query boundaries four and two, in that order. One more
probe splits the selected adjacent pair. The mask true,
false is impossible, so attaching an 80-probe branch there
cannot change the six legal runs. `example_ok` checks
their results and budgets. [ZTreeStudy](../ZTreeStudy.lean) checks 72 resource
settings, twelve of which preserve all six answers.
Reproduce [ZTree](Data/ZTree.csv) with `lake exe ZTreeStudy | cmp - Research/Data/ZTree.csv`.

The comparison tree sees only masks at thresholds and has
no free numeric address operations. The result bounds that
model and does not rule out a specialized arithmetic inverse.
