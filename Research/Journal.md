# Journal

## 01 · Foundation

The starting point was a license-only tree at `9df695c`. The independent
Lean package pins Lean and mathlib v4.36.0. This layer needs only Init.
Use the [reproduction commands](../README.md#reproduce) at each layer.

**Theorem.** `RCompress.Cost.frontier_eq` reduces equality of minimal
attainable costs to inclusion and a covering condition. Every discarded
cost must be weakly dominated by some retained cost. This formulation
avoids assumptions about the existence or uniqueness of an optimum.

**Model.** `Cost.thenDo` adds bits and serial rounds and takes the larger
history distance. The neutral element, associativity, partial order and
monotonicity are proved. The model assumes serial token execution. A
pipeline that overlaps tokens needs a different composition law.

**Reproduction note.** Replaying multiple overlapping module prefixes in
one process produced an intermittent checker crash with this toolchain.
The qualification command uses a single fresh environment with the root
module and all its imports.

**Next.** Specify copy semantics without reference to an implementation.
Derive scalar replay and exact parsability before pruning any matches.
