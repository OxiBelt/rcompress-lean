# Compact FSE construction and sequential intervals

The [alphabet bound](OffsetSpan.md) permits a sparse description
to span more than 1.5 million positions in one compressed block.
The OF entropy table still has at most 256 cells. This study
allocates per active symbol and derives successive intervals
with a recurrence. The unbounded OF reader now uses the
compact path in sequence sections and formatted dictionaries.
The two other sequence columns use their original small fixed
domains. No header bit or table transition changes.

## Compacting an ordered alphabet

Use the `Zstd.FSE.Compact` namespace. At each nonzero frequency
append the current original index and its signed frequency.
Advance the index by the full span of every zero run, including
the triggering zero. The executable accumulates in reverse and
reverses once. It preserves the distinction between positive
one and the special −1.

The [proof map](../RCompress/Formats/Zstd/FSE/LiveIndex.lean)
`original` sends each dense index to its original symbol. It
extends strictly increasingly beyond the live entries so
injectivity has no out-of-range case. Only the finite keys are
needed by the executable. `indices` preserves both the ordinary
list in symbol order and the rare list assigned to descending
terminal slots. `label` uses the placement permutation and
scatter hit rule to transport the entire state vector.
Injectivity preserves the count in every earlier prefix and
in the full vector. Hence both occurrence rank and normalized
frequency are unchanged. `builds` first proves correctness
for a compact table followed by explicit relabeling.

`scan_eq` relates the tail-recursive scan to the full count
reader on every input, including malformed and insufficient
descriptions. It charges the whole skipped span before
recursing. `LiveTransition` exposes the frequency boundaries
as a second, instrumentable machine. `agrees` and `complete`
link its steps back to the scan. A completed step decreases
both the position allowance and bit count. The potential
remaining mass + stored active entries never increases.
Thus `peak` bounds the length of the entry accumulator even
on a rejected path. The inner two-bit continuation loop has
separate finite fuel and stores an accumulated count.

## Fusion

At log L the table has T = 2^L states. Compute one initial
interval per active mass using [the split geometry](FSE.md).
For each compact symbol encountered in the spread vector,
output its cached cell, including the original symbol. For a
cell of width w and base b let u = b + 2^w. When u = T the
next interval starts at zero and has width w − 1. Otherwise
it starts at u and retains width w.

`advance`, `trajectory` and `atRank` prove this recurrence.
The wide intervals end at T and the narrow intervals start
at zero. The recurrence only needs to be correct when there
is another visit. It can update unconditionally on the last
visit because the value is never observed. `walk_at` maps
the cache to the earlier occurrence count, and `fusedBuild`
proves equality with the dense builder. `readTable` uses the
fused variant. `equal` proves identity of all cells and
the exact remaining bytes. `Seq.Column.transmitted_eq` ties
the selected path to the original sequence and dictionary
specifications.

## Explicit cost model

Let S count described positions and A count nonzero frequencies.
Count one logical scalar slot per entry of each named temporary
structure, charged once. A pair costs two, a cell three.
This is a layout model. It excludes intermediate list and
array copies, reverse accumulators, runtime object headers,
shared spread positions, final output tables, input materialization
and compiler ownership behavior. Physical peak bytes and allocation counts require separate
measurement.

| Structure or operation | Dense | Compact, fused |
|---|---:|---:|
| Frequency representation | S | 2A |
| Mass and occurrence arrays | 2S | 0 |
| Projected active weights and current cells | 0 | 4A |
| Total charged temporary fields | 3S | 6A |
| Evaluations of split normalization | T | A |

The new path also advances the cache T times. Do not price
a cache advance as free. The comparison only counts the two
named axes. `comparison` proves A ≤ T and the exact storage
crossover 2A ≤ S. `maximum` bounds the compact layout by
1,536 fields and 256 split setups at log ≤ 8. A full log-five
table with all masses one doubles the field count and gives
no split saving (`negative`). The [widest legal block](OffsetSpan.md)
has S = 1,572,797 and A = 2, giving 4,718,391 versus 12.
The input bit representation still scales with the supplied
suffix. These counts concern table construction.

## Independent checks

```bash
set -euo pipefail
lake build LiveStudy
lake exe LiveStudy --oracle
lake exe LiveStudy --examples | cmp - Research/Data/LiveCases.csv
```

The oracle enumerates every distribution of mass 32 with two
or three active positions among six, including both encodings
of unit mass with different placement semantics. The 11,655
distributions go through the dense reference, compact-then-map
and fused construction, with a nonempty tail. All 65,536
two-byte words are compared at maximum log 8 and position
limit five. There are 1,074 successes. A separate recurrence
test checks 174,096 occurrence intervals for all masses at
logs 5 through 9. The [synthetic cases](Data/LiveCases.csv)
include the large-span extremum and fully occupied controls.

[Corpus rows](Data/LiveTables.csv) come from 55 complete files
across five Zstandard settings. Columns are compared separately
for each source and setting. Only transmitted normalized tables
count. The study also applies both algorithms offline to LL and
ML. Pairwise frontiers use the two model axes. Every aggregate
row kept both candidates.

| Column | Transmissions | Fields, dense | Fields, compact | Splits, dense | Splits, compact | Tables with 2A ≤ S |
|---|---:|---:|---:|---:|---:|---:|
| LL | 300 | 16,755 | 30,498 | 95,808 | 5,083 | 6 |
| ML | 302 | 26,892 | 41,820 | 98,496 | 6,970 | 14 |
| OF | 305 | 13,956 | 24,582 | 68,544 | 4,097 | 0 |

The OF choice prioritizes a resource bound independent of the
announced span. The corpus illustrates its additional field cost. All 55 files passed both decoder paths, including the
narrow-window cases. The dictionary fixtures and maximum frame
also passed. Reproduce the table from the prepared
[Canterbury directory](Corpus.md).

```bash
set -euo pipefail
export LC_ALL=C
{
  first=yes
  for f in *.bin
  do
    ../../.lake/build/bin/LiveStudy "$f" > ../live-one.csv
    if [ "$first" = yes ]; then head -1 ../live-one.csv; first=no; fi
    tail -n+2 ../live-one.csv
  done
} | cmp - ../../Research/Data/LiveTables.csv
```

## Implementation handoff

Keep the logical index and compact index separate. A label
from a dictionary can exceed the in-frame bound. Match the
index type to the caller's dictionary limit and check all
position additions before advancing. A fixed OF cache can
hold 256 cells regardless of S. Precompute the initial cells
only after checking the normalized mass and at least two
symbols. Emit the old cell before updating it. Construct
states in increasing decoder-state order after the spread.
A traversal in spread order changes occurrence ranks. Preserve
the proof tests for last visits and rare cells. The earlier
`Compact.table` supplies an intermediate oracle for a port
that separates relabeling from interval construction.
