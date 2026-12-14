# One known starting phase needs 609 states

Fix the bit position p before any tokens arrive. Only
the answer at p is required after any continuation.
This changes the observation in the
[746-state problem](GuardClasses.md). The attainable
minimum is **609 states for every p**. This smaller
partition still needs ten bits. The [shared-row
implementation](PassRows.md) has a different objective
and a smaller table footprint.

Write n for token count, a for the sum of the
seven/eight/ten charges, r for accumulated phase at
position zero, and u = a−7n. The arithmetic predicate
and the assumptions about valid paths are unchanged.

## A copy recovers the other phases

[KnownCopy](../RCompress/Cost/KnownCopy.lean)
proves the critical reduction. Suppose two summaries
agree at p on every suffix. After extending both by
a copy of distance one and length three they agree on
every remaining suffix at *every* position. To simulate
another query q, replace the first copy by another of
length three. Select its extra-bit count congruent to
q−p modulo eight from 0…7. Its allowance is still ten,
and its fixed length moves the answer to exactly the
requested phase. All representatives have distance at
most 257.

The extended state has a continuation with a nonconstant
phase answer precisely when a ≤ 77 and u ≤ 14. Call
the original state strong in this case. For strong
states the extension preserves whether the short-count
exception matters. The resulting phase and allowance
recover the original phase and allowance by subtraction.
Thus every strong state retains its entire previous
equivalence class. A weak state cannot merge with a
strong one. [KnownIndex](../RCompress/Algorithms/KnownIndex.lean)
checks the correspondence and retains these inclusive
intervals of the earlier numbering.

| Old first and last | Retained labels |
|---|---:|
| 7…167 | 161 |
| 176…239 | 64 |
| 256…303 | 48 |
| 328…351 | 24 |
| 376…665 | 290 |

## The 159 remaining labels give 22 behaviors

[KnownTail](../RCompress/Cost/KnownTail.lean)
derives a horizon k = max(1,10−n) with 1 ≤ k ≤ 5.
A present rejection lasts forever. For an accepting
weak state, any continuation longer than k fails.
Up through the penultimate position ordinary short
count behavior applies, including the test for a
literal at a total of nine tokens. At the horizon
the minimum resulting allowance a+7k is at least 85.
A copy adds three more than a low literal, pushing
the result above the maximum possible 87. Only pure
literal continuations with at most two high literals
can pass.

Let z = (r+p) mod 8. A final continuation with H
high literals adds H to the phase as well as H to
the allowance. Consequently it passes exactly when
a+7k ≤ 80+z and H < 8−z. This last inequality
disallows phase wrap. [KnownEnd](../RCompress/Algorithms/KnownEnd.lean)
normalizes the one-step case where either literal
class works. It is equivalent to a countdown that
requires a literal on its last step.

| Shape | Count |
|---|---:|
| Permanent rejection | 1 |
| Accept only the empty continuation | 1 |
| Up to one, two or three tokens, with or without requiring a literal by the last step | 6 |
| Up to four, requiring a literal at the last length | 1 |
| Empty or one low literal | 1 |
| Horizons two through five, with zero, one or two high literals allowed on the final step | 12 |

In the last row, at horizon five a literal must also
have occurred by step four if queried at that step.
Each horizon through four in this row already has an
earlier literal. [KnownTags](../RCompress/Algorithms/KnownTags.lean)
bounds the codes and checks each normalization.
[KnownSeparation](../RCompress/Cost/KnownSeparation.lean)
uses short continuation probes to distinguish the
22 answers. [KnownSlots](../RCompress/Algorithms/KnownSlots.lean)
constructs witnesses for all 609 labels for every
starting position. [KnownMinimum](../RCompress/Cost/KnownMinimum.lean)
proves the injectivity lower bound using only paths valid
from a common preset of at least 257 bytes.

## Table and experiment

Build `Known.build p` once per desired position and call
`Table.ask` for each parse. [KnownMachine](../RCompress/Algorithms/KnownMachine.lean)
proves the traversal equivalent to `Screen.quick`
on all inputs. Ten successors per row at ten bits and
one bit of output per row give 7689 logical bytes with
contiguous bit packing. The vectors in Lean represent
the logical transitions. A real implementation can
trade packing overhead for larger aligned fields.
The price excludes table preparation and per-token
classification. Materializing all eight fixed-position
tables separately would duplicate a large number of
transitions. Compare the arithmetic guard and one shared
rotation table first. The smaller state count alone
does not justify a separate implementation.

[KnownStudy](../KnownStudy.lean) starts from the
all-position transition graph and partitions it by
the chosen output bit and the current class of each
of the ten successors. Initially all successors have
one common label. Refining until stable gives the
[same trajectory](Data/KnownRows.csv) for each p.

    2 61 146 248 352 447 522 573 600 609 609

The program checks a bijection with the independently
derived labels and compares 7460 transitions at each
phase. All 59680 checks passed. These refinement steps
are experimental observations. The minimum follows from
the proofs independently of the convergence test.

```bash
set -eo pipefail
lake exe KnownStudy | cmp - Research/Data/KnownRows.csv
```
