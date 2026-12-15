# Prepare two prices once per policy

Computing an [opening fee](ContainerRestartFees.md)
from count expressions on every block could cost
more than the [queue work](ContainerRestartWork.md).
[TilePrepared](../RCompress/Formats/Container/TilePrepared.lean) prepares the three possible rank widths and
the tag width from the shared cap and depth. Store
just two opening fees and the depth in the update
state. The choice needs only the first tile of
each nonempty block.

The prepared insertion carries the current prefix
price and a predecessor reference. Both queues
then update as before. `move` proves equality
to the former transition. `selected` equates
final plans after the backward reconstruction.
`optimal` compares wire length against every
admissible subdivision of the given greedy grouping.
A different initial block grouping, cap or tag
scheme is a separate search problem.

The complete interface returns a run count and
bit list. `inverse` decodes the original tile
word with trailing bits untouched. A port must
specify how to transport the count, depth and
cap. It must retain the tag validation step. The
proof of concept still computes ordinary rank
expressions during field emission. Preparation
specifically removes recomputation from planner
updates. Its initial setup and arithmetic widths
remain costs of changing policy.

## Evidence

[TPreparedStudy](../TPreparedStudy.lean) compares the selected plan to the
unprepared FIFO solver and checks the complete
stream and trailing bits on 1,488 cases. There
are 5,442 group starts, including 2,106 led by
padding and 3,336 by resources. The solutions
use 2,694 runs and 86,010 tag and payload bits
in total. At cap 103, depth one needs 2,405 bits
across the tested inputs. At depth 32 there are
seven fewer runs but the total is 2,702 bits.
A wider tag alphabet can erase the gains of
longer dependency chains.

Replay [TPrepared](Data/TPrepared.csv) with `lake exe TPreparedStudy | cmp - Research/Data/TPrepared.csv`.
