# Packing the pending predefined coding key

## What the bound contains

For the [delayed literal state](ZstdJointSplit.md) the
finite transition tables have four literal classes and
three match classes. A nonfinal pending entry can have
twelve combinations. The final one has successor literal
class zero and only three combinations. A single distinguished
raw state handles the absence of any sequence.

[BitClasses](../RCompress/Formats/Zstd/Joint/BitClasses.lean) verifies the field bounds directly against all table
entries. Encode a pending key using a fifteen-way residue
and the count of preceding literals. Add one so that zero
denotes the raw state. Under the stated limit there are at
most 1+15·131073 values and they fit in 21 bits. The proof
includes the upper count even when it cannot fit in the same
physical block as a match. It does not prove that every
syntactic record is independently reachable or necessary.

For n remaining bytes, a [parser row](DirectSearchSpace.md)
contains at most (1+15(n+1))(n+1)w labels by the profile
projection. The state key alone says little about the whole
table size. Accumulated costs, pending issue profiles, token
links and the price of the match search remain separate.

## Evidence

[ZClassStudy](../ZClassStudy.lean) enumerates the pending fields for eleven count bounds,
up through the full 131,072 grid. It checks the distinguished
zero by the definition and checks every pending combination
by decoding the arithmetic index. Short cases additionally
check real row keys on a periodic input. At length 32 the
full table retained 9,260 labels. That observation motivates
testing unequal-key continuation dominance. Reproduce [ZClass](Data/ZClass.csv)
with `lake exe ZClassStudy | cmp - Research/Data/ZClass.csv`.
