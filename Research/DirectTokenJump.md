# Direct issue pricing in one token pass

## Token interface

Update the [carry](DirectCarry.md) by offering a literal at
capacity w and applying [the whole-copy formula](DirectPeriodJump.md)
to each copy. `folded` in [TokenJump](../RCompress/Algorithms/Waves/TokenJump.lean) inducts on a legal parse.
The scalar execution proof supplies positive distances and
keeps the occupancy in [1,w]. The final carry is identical to
scanning the full maximal operand list.

Price evaluation uses a constant number of integer operations per
literal or match and two persistent natural fields. `no_more`
bounds issued waves by output bytes. On validated data with
length credit k this needs one counter through k and occupancy
through w, besides the input and fixed parameters. Implement
the preflight and the charge update with bounded arithmetic.
The operation model includes a small number of integer
divisions per match. Cheap arithmetic on short runs can be
preferable. A token transfer is not priced as a single CPU cycle.

`packets` allows the fold to cross any packet boundary with
no reset. `continuation` supports common-suffix pruning.
`raw` identifies the special zero parameter with no period
skipping. It is a control for comparison, and cannot authorize
a history shorter than a mandatory copy distance.

## Replay

[DTokenStudy](../DTokenStudy.lean) compares transfers, byte scans, unit-fee rolling
optimization, every token split and the greedy replay on
480 controls. The passes visit 7,800 tokens against 65,640
operand positions. On 195 controls the issue count strictly
decreases from the original stream. The all-literal case gets
no reduction in visited positions. The separate width and
parse rows of [DToken](Data/DToken.csv) retain the original and final prices.
Reproduce with `lake exe DTokenStudy | cmp - Research/Data/DToken.csv`.
