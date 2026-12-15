# Whole-period choices for individual lanes

## From a rule to a search space

Fix a preflighted LZ parse and a history limit C. A lane at zero-based
offset i in a match of distance d can read back (q+1)d bytes provided
qd ≤ i and (q+1)d ≤ C. The first q hops stay within this match.
The final one may enter a previous match or initial history. The
source bytes are equal by the original periodic equation. There is
no obligation to make successive offsets choose compatible q values.

[RebaseFamily](../RCompress/Algorithms/Waves/RebaseFamily.lean) gives a relational specification. `Word` constrains a single
fragment, `Program` concatenates them, and `Program.read` proves
the byte equation for the entire result. The full-distance requirement
is deliberate even when a lane might be supplied by forwarding. This
is a bound on the largest logical backreference, without subtracting
temporary on-chip storage or assuming an address is actually loaded.
It excludes moving a literal, exploiting incidental equal bytes,
reparsing and forwarding directly across a second match boundary.

## Feasibility and size

The first byte of each match forces q = 0, hence d ≤ C.
The [maximal rule](WavePeriodicOrder.md) witnesses the converse.
Use `exists_iff` only after validating the original parse. Neither
the empty choice set for invalid matches nor the arithmetic for a
ceiling below d can turn an invalid stream into a valid one.

For a positive d the finite lane oracle has exactly
min(⌊C/d⌋,1+⌊i/d⌋) entries. `choices_iff` proves membership both ways.
Distinct multiples and independent offsets give the product of
these counts for a copy. With d = 1 and C ≥ n the product is n!.
This elementary counting argument motivates reducing the family
before scheduling it. The product is evaluated directly in the study.

## Checks and handoff

[WFamilyStudy](../WFamilyStudy.lean) changes one operand at a time on 24-byte copies, compares
against scalar periodic expansion and checks feasibility and the
largest issued distance. Reproduce [WFamily](Data/WFamily.csv) with `lake exe WFamilyStudy | cmp - Research/Data/WFamily.csv`. Of 144 controls
77 are feasible. The 4,915 probes are local replacements. At d = 1,
C = 24 the analytical count is 620448401733239439360000, far beyond
the number of tested combinations. The universal statement comes
from the proof. Retain the independent choices for a short oracle.
A scalable evaluator needs a schedule-preserving reduction first.
