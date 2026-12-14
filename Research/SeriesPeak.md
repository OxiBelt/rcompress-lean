# A peak budget across independent choices

## Model

Each row is a list of admissible choices for one independent
component. Each option has a byte length and a peak requirement.
For a schedule taking one option per row, sizes add and peaks
combine by maximum. This covers serial frame processing with
one reusable largest buffer. It does not describe concurrent
retention or cross-frame state dependencies. Empty rows mean
infeasibility. An empty series has the zero bill at this level.

For a cap W, take the least byte cost in each row among choices
fitting W. Break ties by smaller peak, then by input order.
[PeakOrder](../RCompress/Core/PeakOrder.lean) proves this
selection rule, including rejection of an infeasible row.
[PeakSchedule](../RCompress/Core/PeakSchedule.lean) proves
global optimality at fixed cap by compatibility of lexicographic
minimization with addition and maximum. Every successful answer
is Pareto efficient. Conversely, calling the selector at an
efficient point's own peak recovers its exact bill.

[PeakFront](../RCompress/Core/PeakFront.lean) proves that the
set of all distinct efficient bills is obtained by running
the selector at zero and all listed peaks. For M total options
there are at most M+1 queries. The minimum feasible cap is the
maximum of row minima whenever a schedule exists.

## Reducing many thresholds to two

Suppose a common function g satisfies g(w)≥w. Require that
whenever a cheaper alternative exceeds w and another option
in the same row fits w, the cheaper alternative has peak
exactly g(w). The choice of g can depend on the problem, but
must work across all rows.

Let m be the minimum feasible cap. Consider any competitor
with peak u. Compare its row choices with a schedule at m.

* Where the baseline is no more expensive, keep it.
* Retain a cheaper competitor choice that already fits m.
* Any remaining cheaper choice has peak exactly g(m).
  Such a choice is impossible if u is below g(m).

The resulting schedule costs no more than the competitor and
fits m or g(m), using m whenever u is below g(m). At either
level, fixed-cap optimization can only improve it. For an
efficient competitor both coordinates must be equal after
this operation. [PeakJump](../RCompress/Core/PeakJump.lean)
proves this argument, including the infeasible case.
The frontier has at most two points for any number of rows.

## Counterexample and workload study

[PeakExample](../RCompress/Cost/PeakExample.lean) disproves
an unconditional shortcut. Take two rows each offering (7,1).
The other choice is (6,3) in one and (6,4) in the other.
The exact efficient bills are (14,1), (13,3) and (12,4).
Testing only the first and last peaks loses (13,3).
No common jump function exists for these rows.

`lake exe PeakStudy` emits the [exhaustive results](Data/PeakStudy.csv).
The oracle enumerates Cartesian products and directly compares
each pair of bills for dominance. The general method matched on
all 14,762 ordered instances of up to four rows. The common
family rounds peaks up to multiples of four. The specialized
method matched all 7,381 of those, with 69,905 enumerated
plans. Removing the condition yielded 4,380 misses in 7,381
instances of the second family, containing 88,741 plans.

Charge one visit per option in an evaluated row, excluding
result materialization, list handling and deduplication.
The all-peak bound is M(M+1). Computing the minimum cap and
running the two selectors costs at most 3M visits.
Across the common family these upper bounds sum to 415,712
and 152,544. The direct reference implementation retains the
rows and uses recursive lists. A port can keep a cursor per
pass and write witnesses for selected points, with separate
accounting for replaying the input or retaining its choices.
The reduction assumes the structural condition has already
been proved for the family. Testing only a few sample peaks
would be insufficient to justify dispatch.
