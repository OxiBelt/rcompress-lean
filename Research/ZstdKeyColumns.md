# Contiguous records or five byte columns

## Two data layouts

[KeyColumns](../RCompress/Formats/Zstd/Joint/KeyColumns.lean) uses [the five-octet representation](ZstdKeyOctets.md).
In one layout, adjacent records start five bytes apart in
one byte array. In the other, the five byte positions live
in five separate byte arrays with matching indices. Each
index read uses exactly five option-valued accesses. Both
implement the same lookup on the original word array,
including beyond its end.

The payload footprint is exactly 5N in both layouts.
This excludes allocation headers, padding, and the cost of
building the arrays. The prototype creates the columns
in five passes. A future implementation may form all five
during a single traversal.

## Boundary controls

[ZColumnsStudy](../ZColumnsStudy.lean) checks every index and two beyond each of thirteen
lengths. Assuming a 64-byte aligned start, 16 of 257
row-major records span a 64-byte boundary and 224 are
not aligned to eight bytes. The columns use one sequential
byte stream per plane. This arithmetic estimates access
shape only. It measures no cache activity. Reproduce
[ZColumns](Data/ZColumns.csv) with `lake exe ZColumnsStudy | cmp - Research/Data/ZColumns.csv`.

A row layout supports a local fetch of one full key.
Columns can support simultaneous comparisons against a
common query, with later planes read only for survivors.
Which plan is attractive depends on the query and data.
