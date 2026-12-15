# Release addresses at the exact source cut

An entry pointer moves when its chunk belongs
to the suffix after the intended directory.
The tricky extra field is the location of the
first repeated metadata chunk. It need not be
a copied resource entry, and later repeats must
not replace the first.

[PointerRelease](../RCompress/Formats/Container/PointerRelease.lean) starts from the physical location list
with no inserted directory. Number queries by
the number of chunks on the right. Time zero
puts the directory at the end. Going backward
one gap increases the suffix by one chunk.
Assign each copied entry its original address
and the suffix size that first includes it.
Make one additional record for the first echo
if present. Padding advances the cursor and
changes the time but contributes no copied row.

## Link to the single-gap writer

At shift zero the [placement template](ContainerDirectoryWriter.md)
reproduces the ordinary directory on the concatenated
source. `timed` proves that the moving address
list at the selected gap equals the active records
in this catalogue. For a valid unshifted directory
`one_gap` then equates the clock price with
the single-template solver. `compact` bounds
the catalogue length by the number of copied
entries plus one.

A port should count original chunks, including
padding, when computing release times. Confusing
copied-entry ordinals with chunk ordinals can
move the first echo at the wrong gap. Keep
address checking and order admission separate
from the event schedule.

## Replay

[DLocusStudy](../DLocusStudy.lean) enumerates 9,331 lists through length
five and 54,121 cuts. The run includes 7,966
lists containing repeated metadata. It checks
the catalogue bound and compares every address
and price against the independent split model.
There are 37,826 records and 292,460 positive
growth events in this test set.

Replay [DLocus](Data/DLocus.csv) with `lake exe DLocusStudy | cmp - Research/Data/DLocus.csv`.
