# An executable minimum-history witness

## Reconstructing an answer

For a caller who requests the least history satisfying a given
price ceiling, [the search](WaveShortcutPlan.md) supplies a limit c.
Recover a minimum-price path on the maximal program at c.
If the actual demand were lower, the same operands could be
certified at that lower demand, contradicting minimality. Any
competitor with demand at most c has a valid spelling at c, and
its schedule transports to the chosen maximal program.

[VerifiedChoice](../RCompress/Algorithms/Waves/VerifiedChoice.lean) packages these two arguments in `Certified`. Each returned
witness has an exact price and logical history, valid operands,
a valid schedule and checked constraints against **all**
independent programs allowed under the outer limit.
`Certified.replay` executes the schedule. `impossible` is a
two-way specification of failure on a validated parse, even
when the menu contains no usable mode. The result does not
select one universal policy across workloads.

## Cost and evidence

Retain just the scalar responses while searching. Rebuild
the selected program and run the task-producing solver once
on success. Task storage and predecessor information can be
significantly larger than price-only scratch. A later implementation
can study re-execution versus retention independently.

[WChoiceStudy](../WChoiceStudy.lean) enumerates programs and all partitions before assigning
a fee, including empty menus and zero direct fees. It charges
each plan its actual largest distance and checks the chosen
pair lexicographically against every affordable pair. There are
1,413 program and menu combinations, 120,856 charges, 3,528 queries
and 1,594 successes. The successful plans replay 2,720 issues.
Reproduce [WChoice](Data/WChoice.csv) with `lake exe WChoiceStudy | cmp - Research/Data/WChoice.csv`.
