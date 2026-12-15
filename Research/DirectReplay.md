# A checked direct reader without path tables

## Pipeline

Preflight tokens and positive width before charging any work
proportional to expanded length. Clamp the history budget to
the applicable window. Run the [token-only inverse](DirectPolicy.md)
at the desired issue ceiling. On success reconstruct just one
[greedy task log](DirectGreedy.md) by consuming generated runs.
Finally replay the actual operands into the [bounded issue
machine](WaveBandExecution.md).

[DirectReplay](../RCompress/Algorithms/Waves/DirectReplay.lean) proves the witness contract against all legal partitions
and all admitted lane choices. `accept` characterizes the result
for any left-fold consumer. Unlike the general weighted policy,
this direct engine requires a positive w even on empty input.
The caller supplies one physical mode with unit price.

## Work and retention

Before reconstruction, O(T log(w+1)) arithmetic work suffices
for T tokens. Constructing the witness and issuing bytes still
visit the output positions. Both passes consume generated
operands in order. The greedy log needs one task per issue
rather than a dynamic-programming row for every endpoint.
Final execution retains the selected history and at most w−1
unfinished operands between pushes, besides tasks, consumer
storage and transient issue data. The Lean list representation
can have significant traversal and allocation costs.

## Controls

[DReplayStudy](../DReplayStudy.lean) compares source admission and resource outcomes with
the full path solver and checks successful sink output against
scalar decoding. Among 8,640 calls, 2,028 succeed with 9,765
total tasks. Both solvers agree on objective values. In 373
cases they return different plans, as permitted under ties.
Reproduce [DReplay](Data/DReplay.csv) with `lake exe DReplayStudy | cmp - Research/Data/DReplay.csv`.
