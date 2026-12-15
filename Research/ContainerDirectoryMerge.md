# Reconcile directory rows on either side of the index

A central directory can precede, follow or straddle
the listed resources. [RFC 9841 §8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10)
requires complete correspondence. [DirectoryDebt](../RCompress/Formats/Container/DirectoryDebt.lean) implements
the comparison as a three-state fold on located
chunks.

## One pending side

Before seeing a directory, keep each contributing
entry in reverse order. On arrival reverse the
observations and remove that prefix from the
advertised rows, checking exact entry equality.
Store the directory position, repeated-metadata
pointer and still unverified rows. Subsequent
contributing chunks consume one pending row each.
A failed comparison, an excess observed entry or
a second directory enters permanent mismatch.

At closure require no unmatched rows and the
correct first repeat position. Without a directory
there must be no repeat pointer obligation.
`exact` equates the successful result and pointer
with the preexisting directory predicate for
arbitrary located lists. This consumes chunks
after they are parsed. It does not parse a
directory body incrementally.

Store the earlier side in a structure with cheap
prepend or append and keep a cursor for the later
side. Removing matched entries at the front of
a copied flat array by shifting the suffix would
add unnecessary work. The list semantics compare
in order, with one reversal when needed. A copied
header can have variable length and retaining
the full original body changes memory costs.

## Evidence

[ODebtStudy](../ODebtStudy.lean) inserts the directory at different gaps
among resource sequences. All 94 original cases
agree with the independent check. The 4,432 altered
cases, including duplicates, reject in both paths.
The test isolates directory comparison. A complete
reader still needs the ordering, closing and
execution conditions.

Replay [ODebt](Data/ODebt.csv) with `lake exe ODebtStudy | cmp - Research/Data/ODebt.csv`.
