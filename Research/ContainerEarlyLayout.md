# Early layout rejection without an EOF assumption

[LayoutRefusal](../RCompress/Formats/Container/LayoutRefusal.lean)
identifies three states of the [packet validator](PacketLayout.md)
that can never lead to success.

- The compact or extended ordering code has become zero.
- The footer was followed by an impermissible later chunk.
- Observed and advertised directory rows have already disagreed,
  or a second directory appeared.

An unfinished resource, provisional footer or outstanding
directory rows may depend on a later byte. These are not
permanent failures. In particular an interior directory may
be followed by exactly the promised content.

## Proof and implementation

`irreversible` preserves permanent rejection for each
transition. `terminal` excludes acceptance at any proposed
final size. The fold implication `future` applies to all
extensions with distinct offsets, the premise inherited
from frame syntax. The guarded consumer stops immediately
at these states. The forward and reverse success proofs
show its final output equals inspection of the concatenated
packets.

The guard executes when the chunk is complete. A large
malformed body may still require significant work before
the check. For a later port, ensure the failed state has
no callback for the rejected chunk and releases pending
buffers. Never report final output solely because this
guard has not fired. At EOF run every outstanding check.

## Evidence and limits

[LDeadStudy](../LDeadStudy.lean) compares the early sink to
whole-file inspection for 12,944 original or one-bit changed
inputs. Of the 4,000 with complete syntax, 1,018 passed
layout inspection and 2,308 reached one of the three
absorbing states. The remaining 674 failed at close.
Across syntactically complete cases the counter found
2,212 later chunk visits that could be skipped. It uses
a separate whole-frame parse to know the number of later
chunks. This diagnostic replay is outside the optimized
consumer's operation count. A last-chunk refusal can save
zero later visits. The measurements make no timing claim.

Replay [the table](Data/LDead.csv) with
`lake exe LDeadStudy | cmp - Research/Data/LDead.csv`.
