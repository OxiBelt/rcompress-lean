# Count the constraints produced by a copy

## A lower bound on reverse synthesis

Count coordinates constrained to specific distances in
the positive case of a [packed record](ZstdRepeatRecord.md).
Empty requirements are assigned zero. The derived fresh
case has no more fixed slots, even under the predecessor
rule. In that branch a required third field was already
bound before producing the new first requirement.

Each literal therefore preserves or discards constraints.
An explicit push also cannot add a fixed coordinate.
A repeat substitution introduces at most one new bound
slot. [FieldPotential](../RCompress/Formats/Zstd/Reverse/FieldPotential.lean) proves by induction that any tagged suffix
producing t fixed slots has at least t copies. A fully
specified record requires three.

## Local controls

[YPotentialStudy](../YPotentialStudy.lean) expands the 385 catalog entries over four distances
using five tag families. The 7,700 controls include
invalid takes. Each repeat value increases the count in
244 cases. The explicit family produces 244 unchanged
counts and 254 decreases among its live cases. Reproduce
[YPotential](Data/YPotential.csv) with `lake exe YPotentialStudy | cmp - Research/Data/YPotential.csv`.

This proof counts positions rather than distinct values.
Two equal bound slots still need to be established by the
corresponding operations. The argument leaves open the
number of extra literals needed to generate identity
relations.
