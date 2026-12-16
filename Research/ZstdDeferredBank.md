# Describe the pending ledger with three targets and five flags

## Avoid storing the same distances repeatedly

Place pending targets in order of first appearance.
The first record needs no prior distance. The second
can refer directly to the first target. At the third
record both earlier targets are known. A single bit
chooses which of them is more recent.

Retain one literal flag per record and a terminal flag
only on the last. A false last flag is possible when
the true final command has already been settled.
[DeferredBank](../RCompress/Formats/Zstd/Reverse/DeferredBank.lean) defines the expansion of a pattern to full
records, proves they satisfy the order invariant and
recovers every valid pattern from those records.

[UPatternStudy](../UPatternStudy.lean) exhausts alphabets through size eight. The
largest case has 11,233 patterns including 10,752
three-target forms. Reproduce [UPattern](Data/UPattern.csv) with `lake exe UPatternStudy | cmp - Research/Data/UPattern.csv`.
The round trip on constructed patterns does not yet
establish reachability or completeness. These are
separate obligations before imposing a storage bound.
