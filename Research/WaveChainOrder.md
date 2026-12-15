# When farther shortcuts preserve the ordering of chains

## Relative ordering of two shortcuts

Suppose both programs skip links from a common original graph.
The fact that one skips more links **immediately** need not
imply that its k-th ancestor is farther along at every k.
The alternative can land at a position with a shorter next
jump. This issue is distinct from preserving the original,
unmodified schedule.

[ChainOrder](../RCompress/Algorithms/Waves/ChainOrder.lean) uses the reflexive ancestry relation of the common source.
Require that the first rewrite's parent function preserves this
order. It suffices to check every immediate source edge. Now
suppose the second parent at each index is an ancestor of the
first parent. Applying the two facts in sequence shows that the
k-th second ancestor always lies on the original ancestor path
of the k-th first ancestor. The numerical boundaries can therefore
only improve. `keeps` transfers complete legal schedules.

## Negative result and experiment

Both four-position examples from the
[unrestricted distance test](WaveAncestorShortcuts.md) are
shortcuts of a unit chain. Their immediate destinations are
ordered. Their next-level limits are reversed. The formal
`reversal` theorem includes these conditions and shows why the
first map cannot preserve the original order.

[WOrderChainStudy](../WOrderChainStudy.lean) enumerates all causal numeric parent assignments through
six positions, using distance operations for each. On the unit
chain, ancestry reduces to numeric order. It compares all pairs
with ordered immediate jumps and tests every endpoint at four
depths. Among the 56,700 pairs at length six, 18,628 qualify.
All 1,254 failures lie outside the sufficient condition.
Reproduce [WOrderChain](Data/WOrderChain.csv) with `lake exe WOrderChainStudy | cmp - Research/Data/WOrderChain.csv`.

The ancestry argument is about schedule feasibility. It neither
requires nor proves data equality of arbitrary graphs. An
implementation still needs the separate semantic proof.
Checking all pairs is an oracle expense. The desired optimization
is a structural theorem for a specific shortcut generator.
