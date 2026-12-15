# Tied schedules can differ on the next byte

## Compare terminal states

For a concrete partition, account for its tasks by charging
one per task and leaving the lane count of the last task open.
The empty prefix keeps the incoming state. The [one-issue
comparison](DirectGreedy.md) and monotonicity of this accounting
prove `smallest` in [DirectWitness](../RCompress/Algorithms/Waves/DirectWitness.lean). `witness_state` recovers the greedy
scan's actual state from the reconstructed log, and `replay`
executes its tasks against the original bytes.

At equal charges the selected plan leaves no more lanes used
than any other minimum. This justifies using its state for
continuing a parse. It does not say that every tied partition
can be frozen without a cost. At width two, three literals can
be partitioned [1,2] or [2,1]. Both cost two. The first forces
a new issue for a fourth literal, while the second absorbs it.
`counterexample` certifies the failure.

## Experiment and transfer

[DTieStudy](../DTieStudy.lean) enumerates 239,538 partitions over short examples with
one literal and two distances. Of 32,748 minimum plans, 7,500
have a worse occupancy than the scan. Among 6,768 tied inputs
3,588 have such a plan. The [literal test](DirectOrder.md)
forces an extra issue in every reported case. Reproduce [DTie](Data/DTie.csv)
with `lake exe DTieStudy | cmp - Research/Data/DTie.csv`.

For incremental selection, store the count and occupancy.
A backpointer may reconstruct tasks later. Do not permanently
emit the last issue until its cut is known, and account for
that buffering when pricing latency.
