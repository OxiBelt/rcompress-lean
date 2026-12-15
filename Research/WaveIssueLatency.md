# The exact pending-byte latency bound

## Measure delivery

`Meets` in [IssueLatency](../RCompress/Algorithms/Waves/IssueLatency.lean) runs a consumer which increments once per
actual output byte. At each prefix i it requires a successful
state with at most i emitted bytes and at least i−b. This
defines a pending-output budget independently of the proposed
arithmetic test. The [prefix theorem](WaveIssuePrefix.md)
gives the conservation law. Emitted bytes plus the waiting
count equal received operands.

Each task of k positive lanes has an uncommitted prefix
of k−1. Waiting resets to zero on its last operand.
The maximum waiting count is therefore the largest k−1,
with default zero for an empty plan. `limit` gives the
upper bound and `peak` identifies an attaining prefix.
`exact` proves both directions of the observation contract.
`tight` gives an executable one-task example at every
positive width w using distance w and w initial bytes.

A bound b permits exactly the tasks of length at most b+1.
Restricting the issue menu is tempting, but clipping a width
can change a fee and can identify distinct physical modes.
Carry their original identities through price selection.

## Evidence and scope

[WDelayStudy](../WDelayStudy.lean) checks 4,265 scheduled partitions and 23,424 received
operands by recording the sink count after every push. 966 plans
had no positive lag and 874 attained w−1, including the possible
overlap at w=1. Reproduce [WDelay](Data/WDelay.csv) with `lake exe WDelayStudy | cmp - Research/Data/WDelay.csv`. This is delay in
decoded bytes on a supplied plan. It excludes time spent
acquiring that plan or the next compressed input symbol.
