# Choose how to check the prefix

## Dispatch without changing frames

[PrefixPolicy](../RCompress/Formats/Zstd/Joint/PrefixPolicy.lean) tests equality of the compact state, then switches
between the projected and ordered tests at a parameterized
horizon. Both compute the proved feasible relation. A
common state cancels all future contributions, so the
shortcut also agrees. All choices give identical frame lists.

## Endogenous comparison traces

[ZSwitchContextStudy](../ZSwitchContextStudy.lean) uses the [same decoder-first order](ZstdPrefixRelaxation.md)
with depth three, allowance 24 and 17 buckets on seven
inputs through 80 bytes at issue widths four and eight.
All 25 efficient prices agree with the box search. Tighter
pruning reduces nonterminal labels from 1,414 to 1,307 and
proposals from 9,005 to 8,853. Of 14,549 ordered calls,
7,229 reach factor tables with 148,421 total entries.

At equal unit weights for the components in the
[comparison study](ZstdOrderedContext.md), secondary work
totals 368,644 for direct projection, 181,926 for the
ordered test and 200,884 for switching at sixteen. Direct
wins on the two length-twelve controls. Ordered wins the
other twelve. Reproduce [ZSwitchContext](Data/ZSwitchContext.csv) with `lake exe ZSwitchContextStudy | cmp - Research/Data/ZSwitchContext.csv`.

The tighter rule saves relatively few proposals on the
longer cases, and evaluating both header effects adds
substantial work. Keep the earlier box order as a serious
alternative. The estimates do not assign physical costs
to an insertion, a maximum operation, cache traffic or
a table lookup. The dispatch threshold is an experimental
control, with no recommendation of a universal value.
