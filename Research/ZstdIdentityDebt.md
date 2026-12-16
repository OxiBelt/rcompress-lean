# When an identity link costs an extra token

## Distinguish an equal pair from two wildcards

A nonempty identity-tagged result can arise from value
one only when the first two fields are equal and bound.
The first field must contain the requested distance.
The analogous fact for value two uses the last two
fields. Value three gives a genuine predecessor link.
Equal free slots alone do not qualify.

Thus a nonempty identity pattern lacking such a pair
needs a final backward operation that is either a literal
or an explicit offset. Both cannot increase the [number
of constrained slots](ZstdFieldPotential.md). [IdentityDebt](../RCompress/Formats/Zstd/Reverse/IdentityDebt.lean)
formalizes these cases and defines an extra indicator
exactly for this family. This identifies a possible extra
unit in the lower bound. It does not assume which side
of the stream originally caused the equalities.

## Controls

[YExtraStudy](../YExtraStudy.lean) classifies all catalog states and attempts every
incoming tag with distances from the same alphabet.
Across 13,054 live trials at six distances, 6,936 enter
the extra-step class. None raises the slot count. The
input triple alone would miss this distinction without
its tag. Reproduce [YExtra](Data/YExtra.csv) with `lake exe YExtraStudy | cmp - Research/Data/YExtra.csv`.
