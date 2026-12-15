# Group donors before constructing every complete price key

A [packed signature](DeflateDonorClasses.md) can still cost
more to construct than its lookup saves. The first partition
here uses the [local run fragments](DeflateFlankClasses.md)
and the actual width inserted by an edit. It can be computed
before constructing the whole edited width vector.

[DonorPartition](../RCompress/Formats/Deflate/DonorPartition.lean)
builds one descriptor for each of 285 positions of the donor
source. For a candidate, use the assigned extension width
followed by the distance sequence to correct the final run.
Combine the local key with both the remaining width and the
newly assigned width. The assignment is fixed within this
class. The edited spelling theorem identifies it with a
single set operation on the extended input.

The first partition refines the complete joint signature.
A minimum body-score representative suffices for each local
class. Compute full signatures only for those representatives
and repeat the minimum operation. The final number of classes
is unchanged, the bit cost in the stated edit family remains
minimal, and the produced block represents the supplied token
sequence. The optimized search can choose a different minimizing
representative when several have the same price.

## What work can be saved?

The first set of leaders is a sublist of all eligible edits.
For any nonnegative per-edit charge, summing over that sublist
cannot cost more than the original sum. This bound applies to
downstream work only. It excludes constructing the site table,
updating the boundary run, comparing keys and reducing the
first set. The current list-based partition can be quadratic
in the number of candidates.

[DPreStudy](../DPreStudy.lean) compares minima with a direct
map and decodes the resulting block and suffix. The
[nine-book suite](Data/DPre.csv) reduces 1,134 edits to
101 before full ranking. There are still 80 final classes.
Full ranking charges fall from 17,200 to 2,122 indexed reads.
The flat case falls from 511 candidates to 17, but the
14-candidate case retains all 14.

[Two corpus cases](Data/DPreCorpus.csv) met the donor
condition. They save far less. For `ptt5` the counts change
from 158 to 154, and for `sum` from 283 to 275. The aggregate
rank-read saving there is 504. A later port should measure
the cost of the added classification before making it the
default, especially for inputs dominated by short runs.

Prepare [the corpus](DynamicBooks.md) and replay with

```bash
set -eo pipefail
export LC_ALL=C
lake exe DPreStudy | cmp - Research/Data/DPre.csv
.lake/build/bin/DPreStudy .research-cache/corpus/*.bin | cmp - Research/Data/DPreCorpus.csv
```
