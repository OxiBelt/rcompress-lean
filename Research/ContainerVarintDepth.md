# Minimum binary depth for termination detection

The [associative summary](ContainerVarintLanes.md)
provides a construction. A lower bound requires
a model broad enough to include alternatives
with different intermediate representations.

[VarintCircuit](../RCompress/Formats/Container/VarintCircuit.lean) allows a tree with constants, arbitrary
single-byte functions at the leaves, and arbitrary
binary combination functions. Only the final
Boolean observation of whether a terminator is
present in the first n lanes must be correct.
A tree can read a lane more than once and can
use nonstandard intermediate types.

## Lower and upper bounds

For every required lane, keep the other lanes
as continuations and change just that byte to
a terminator. A circuit omitting that index has
the same result on the two inputs. Thus it must
inspect all n indices. The tree contains at
least n−1 binary joins and at depth h can have
at most 2^h leaves. The constructive theorem
`feasible` gives the converse under this model.

For n = 9 the plan uses nine probes, eight
joins and depth four. Its summaries also recover
the first field. The lower bound already holds
for the weaker Boolean question. Wide primitives,
branching programs, different fan-in and hardware
scheduling are outside this structural cost.
In particular, four levels do not predict a
four-cycle implementation.

## Shape oracle

[VDepthStudy](../VDepthStudy.lean) checks ordered shapes for zero through
nine lanes. Eight leaves have a unique balanced
depth-three shape. Nine leaves have 1,430 ordered
shapes, with 94 achieving depth four. At width
nine all 512 continuation masks are covered.
Use a balanced shape when the objective is binary
depth, retaining a short initial probe as an option
when reading extra lanes is costly.

Replay [VDepth](Data/VDepth.csv) with `lake exe VDepthStudy | cmp - Research/Data/VDepth.csv`.
