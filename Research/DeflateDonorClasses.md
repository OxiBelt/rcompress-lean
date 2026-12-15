# One full metadata price per joint response class

The [run-multiset partition](DeflateDonorGrouping.md)
treats the list of run lengths as part of the key.
A positive-width group can have different lengths and
exactly the same cost at every price. The
[joint key](DeflatePackedJointPrices.md) captures that
weaker equality and preserves the zero-run multiset.

[DCompactModel](../RCompress/Formats/Deflate/DCompactModel.lean)
proves the new partition cannot have more leaders than
the old one. Equality of signatures implies equality of
the metadata charge. Selecting the best body score in
each class, then adding the common charge, preserves
the minimum bit span against the permitted edits and
header and body spellings at any incoming position.
The sparse encoding has the
[140-read bound](DeflatePhysicalReads.md) on the stated
domain. Recompute the actual header on the chosen book.
Only the price transfers between members of the same
class.

[DonorClasses](../RCompress/Formats/Deflate/DonorClasses.lean)
trains the candidate source, checks for the missing
ordinary symbol and active extension, and tries the
repair only when eligible. The regular representation
wins every byte tie. The selected stream is lossless
under the ordinary reader with the declared history.
The gzip and zlib theorems cover any verified training
source, with a supplied dictionary and level for zlib.
The optimum is relative to the fixed tokens and donor
family, excluding alternative parses.

## What the counts show

[DCompactStudy](../DCompactStudy.lean) enumerates nine
book and token cases. The 1,134 edits have 589 distinct
run-multiset charges to evaluate and 80 joint leaders
when counted separately per case. The dense workload
alone moves from 569 edits through 288 multisets to
28 signatures. On the 14-edit workload all 14 survive.
Computing signatures for the complete suite charges
17,200 rank-table reads. The savings in full searches
remain an abstract opportunity. They do not establish
the best runtime choice.

[DRepairStudy](../DRepairStudy.lean) checks ten synthetic
inputs and eleven corpus inputs, including strict
reading, preservation of trailing bytes, both wrappers
and refusal with one byte too little output space.
Across these inputs the regular raw streams total
707,506 bytes. Replacing them unconditionally wherever
a proposal exists costs 707,545. The combined choice
matches the baseline on every input. This is a useful
negative result. Smaller partitions and better bytes
are independent objectives.

## Reproduce and port

Prepare [the corpus](DynamicBooks.md) before running
the full commands. Inputs remain local. The workflow
uses the seven-row quick donor test and the synthetic
writer grid. Compare the [class counts](Data/DCompact.csv),
[synthetic repairs](Data/DRepair.csv) and
[corpus](Data/DRepairCorpus.csv) with

```bash
set -eo pipefail
lake exe DCompactStudy --quick | cmp - <(head -8 Research/Data/DCompact.csv)
lake exe DRepairStudy .lake/drepair | cmp - Research/Data/DRepair.csv
lake exe DCompactStudy | cmp - Research/Data/DCompact.csv
export LC_ALL=C
lake exe DRepairStudy .lake/drepair .research-cache/corpus/*.bin | cmp - Research/Data/DRepairCorpus.csv
for original in .lake/drepair/*.data; do
  name=${original%.data}
  for f in "$name.gz" "$name.trial.gz"; do
    gzip -dc < "$f" | cmp - "$original"
    pigz -dc < "$f" | cmp - "$original"
  done
  pigz -dc < "$name.zz" | cmp - "$original"
done
```

In a port, retain a strict default and a fallback in
the event that the optional search is unavailable.
Cache keys with exact equality, carry the winning edit
and output its own header. Charge the scan, packing
and partition operations in addition to the surviving
header solves. The simple list comparison can still
take quadratic time in the candidate count. Avoid
paying for it on trivially distinct cases until the
benefit has been measured on the intended workload.
