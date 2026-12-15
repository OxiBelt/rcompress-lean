# The minimum cap for an indexed file

## Necessary storage

[SparseDirectory](../RCompress/Formats/Container/SparseDirectory.lean) reasons from [header syntax](ContainerWire.md) and
[layout](ContainerLayout.md). At least one resource must start.
Even with no raw payload its body needs the kind octet, a nonempty
codec field and a nonempty flags field. The smallest complete
copied header therefore has at least four bytes including the
length. Other header types can be shorter but do not eliminate
that mandatory record.

An exact directory must include this resource. The tag, repeated
pointer, row address and copy length need at least four more
octets. Hence no body cap below eight admits a directory, and
below three there is no accepted archive at all. A compact empty
raw resource attains three. The [size witness](ContainerWitnessArchive.md)
attains eight with an actual directory. An extended archive can
still opt out of an index by using the appropriate footer values.

For an extended file `ended` also yields a charged footer without
an entry, followed by no more entries. It uses uniqueness of
actual offsets, rather than assuming that a numeric last address
identifies a unique element of an arbitrary list. The suffix can
be nonempty under the trailing-padding policy.

## Evidence and costs

[KSmallStudy](../KSmallStudy.lean) checks 28 files over caps zero through ten. The mask in
[KSmall](Data/KSmall.csv) sets bit k exactly when cap k succeeds. It includes a
short directory missing the mandatory row and an extended file
with only a footer. The compact and directory minima concern
complete extraction. Do not reject an ordinary prefix merely
because its required resource has not arrived. For full-file
admission a cap below three can be handled by a single size
comparison. Reproduce with `lake exe KSmallStudy | cmp - Research/Data/KSmall.csv`.
