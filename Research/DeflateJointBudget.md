# The least fixed block under a replay ceiling

## Optional query, no universal winner

For a caller-supplied upper limit on direct issues, filter
the [stored-byte frontier](DeflateJointBytes.md) and minimize
serialized size among the survivors. `candidate` in [JointBudget](../RCompress/Formats/Deflate/JointBudget.lean)
recovers a dominating stored block for every feasible physical
competitor. `minimum` proves both feasibility and minimality
of a successful answer. `impossible` characterizes failure at
full search depth.

Every issue covers at most w bytes. Conversely, literals
require no backward history and a literal-only parse can be
packed to the full width. For width w>0, source length n and
issue budget b, feasibility is exactly n ≤ bw. This holds
even at history zero. The early check can avoid all search
on infeasible inputs. In fixed-width arithmetic compare the
ceiling quotient to b or use a checked product. The Lean
model uses exact naturals.

## Verification and transfer

The optimality domain includes all physical final fixed blocks
within the modeled grammar, prescribed preset, history allowance
and issue ceiling. It excludes additional block types and
entropy modes. Reuse this conditional query as a subroutine,
with the full price set retained for different policies.

[FBudgetStudy](../FBudgetStudy.lean) checks seven sources across six widths and five caps,
including the [standalone loss witness](DirectMatchWitness.md).
All 1,620 budgets agree with full parse enumeration and actual
packed lengths. The 1,075 successful outputs total 7,730 bytes
over separate queries. There are 71 strict size improvements
when increasing the budget between feasible neighbours.
Reproduce [FBudget](Data/FBudget.csv) with `lake exe FBudgetStudy | cmp - Research/Data/FBudget.csv`.
