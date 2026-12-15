# Merge release-stamped price columns

Start with the [release catalogue](ContainerAddressStamps.md).
Each address generates its remaining positive
thresholds with the corresponding release time.
The release order and threshold order need not
agree. A merge must keep each threshold associated
with its correct release.

[PriceColumns](../RCompress/Formats/Container/PriceColumns.lean) forms ordered streams for the eight radix
levels and combines them with a three-level merge
tree. It proves permutation of the original
marked list, sorted thresholds and equality of
the resulting release schedule with independent
pricing. These properties are distinct. Merely
sorting the threshold numbers without their
release data would not justify the transformation.

## Bounds

With r records, e positive events and n queries,
the model prices initial address merging, three
event merge levels and threshold settlement.
The comparison bound is

    max(0,r−1) + 3e + max(0,e+n−1).

Using e ≤ 8r gives at most 33r+n comparisons
and 8r attempted deferrals. The array calendar
takes n cells in addition to the records and
events. This excludes generating the marks,
writing the actual directory, transient merge
buffers and allocation. In a port, a shared
immutable catalogue and cursors can replace
materialized per-level traversals if the same
ordering and multiplicity laws are preserved.

## Replay

[DPassStudy](../DPassStudy.lean) varies source size and padding stride.
The 40 cases use 1,294 records and 9,283 positive
events. The shared path pays 13,472 merge tests
and 1,742 threshold tests, with 186 deferrals.
The sum of independent comparison costs is
1,452,911. At 256 chunks and padding stride
one there are no chargeable addresses, so both
paths perform zero such comparisons despite
returning 257 prices. Account separately for
that output work.

Replay [DPass](Data/DPass.csv) with `lake exe DPassStudy | cmp - Research/Data/DPass.csv`.
