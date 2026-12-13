# Field-sized Brotli reads and a budgeted selector

The [tree-level parser](BrotliStaged.md) caps each atomic read
at the largest tree. A finely split parser has a different
tradeoff. It can stop within a tree with at most **23 unread
bits**. The cost includes a continuation at each short field
and a partial description of the tree under construction.

## Tightening the width decoder

The reference grammar for a complex prefix code uses a recursion
allowance decreasing by one per repeat, then checks the size of
the decoded suffix. The new loop keeps three independent pieces
of information, the last repeat state, remaining Kraft space and
remaining alphabet positions. For a decoded extension of count
k and width v, first check

- 0 < k ≤ positions,
- v ≤ 15,
- k times the Kraft charge of v fits the remaining space.

Then prepend k copies of v to a reversed accumulator. Subtract
both charges before continuing. Empty Kraft space finishes the
loop even if unused positions remain. Each accepted width enters
the accumulator once. Reversing it once replaces repeated tail
length checks. This accounts for logical list operations.
Book construction and lookup are additional work.

`Fine.resize` proves that the same suffix can be read under any
adequate position budget. It reconstructs the expansion program
and uses the stopping condition of its final slot. `shorter` and
`refineRead` replace the post-check by the front charge.
`loop_ok` proves equality with the independent width grammar,
including failure. See [TightLengths](../RCompress/Formats/Brotli/Staged/TightLengths.lean)
and [FineLengths](../RCompress/Formats/Brotli/Staged/FineLengths.lean).

The early count check is essential. In `Fine.underflow` a
singleton code emits repeat tag 16 with low bits 00 and previous
width 15. Three repetitions consume three units of available
space, but only one position remains. Saturating subtraction
produces zero positions and zero space. An unchecked loop
accepts the empty continuation and keeps all three widths.
The grammar rejects. This is a local state counterexample.

## Atomic reads and assembly

`Fine.tree_ok` proves a bound of n + 19 successful atomic
reads for an n-symbol prefix tree. This covers a two-bit
mode, up to 18 auxiliary entries and at most n extension
operations. Simple code descriptions use at most six reads
after the mode. Auxiliary symbols cost at most five bits,
plus at most three for a repeat. Simple symbol identifiers
need at most eleven bits. Context map entries split into
a symbol and an optional field of at most sixteen bits.
The longest remaining elementary read is the 24-bit extra
field of a block length. `Fine.bound` gives 585,757 completed
reads at most and one extra attempt per packet, counting one
empty scan for a zero-packet list. This bound allows nominal
distance symbols before the final active-range check.

`Staged.Method` separates the readers from the field order.
`Works.model` checks their composition against `Brotli.coding`.
The map loop is shared and keeps a decreasing count of unfilled
entries. `Script.Safe.widen` lifts an individual certificate into
a common read budget. The component limits are explicit in
[Policy](../RCompress/Formats/Brotli/Staged/Policy.lean).

| Switchable unit | Required bits for a single read | Coarse dispatch bound | Fine dispatch bound |
|---|---:|---:|---:|
| One category | 1,614 | 1 | 325 |
| Mode vector | 512 | 1 | 256 |
| Context map tree | 1,432 | 1 | 291 |
| Map run | 31 | 1 | 2 |
| Literal tree | 1,352 | 1 | 275 |
| Command tree | 3,592 | 1 | 723 |
| Distance tree | 2,672 ordinary or 5,352 extended | 1 | 1,147 |

The budget w is an inclusive limit on bits in an atomic read.
The pause bound is w − 1. The feasible family requires w ≥ 24.
No claim rules out other parsers with smaller elementary reads.
The policy chooses one of two readers for each row, shared
across all instances of that row in the header. Direct fields
outside these seven rows remain unchanged. The dispatch bill
charges the maxima for three categories, one mode vector, two
map trees, 17,408 map entries and 256 trees per data family.
Eight further calls cover four scalar fields and two pairs
of map control fields.

For every admissible choice, `Choices.support` gives a proof
of the bill and the same parse. `Choices.select` uses one
comparison per row and takes the coarse choice whenever it fits.
`selected` proves feasibility, and `optimal` proves minimum
**bill** by componentwise dominance. `tradeoff` bounds actual
successful calls by the bill of any other feasible policy.
`exact` includes the remaining input for all bit partitions.
`savings` inherits the whole-header comparison. This result
does not minimize actual work on a particular header.
For example a single map run can cover many positions and a
single-symbol tree can terminate immediately.

## Replay and results

```bash
set -euo pipefail
lake build FineStudy
lake exe FineStudy --oracle | cmp - Research/Data/FinePrices.csv
lake exe FineStudy --quick | grep '24564 bitwise prefixes, 128 bitwise complete controls'
lake exe FineStudy --profiles | cmp - Research/Data/Fine.csv
```

The [price oracle](Data/FinePrices.csv) enumerates 128 policies,
both flags and every budget from zero through 5,352. Its independent
seven-row cost and maximum-width calculation finds eight changes
per flag. Smaller budgets through 23 are infeasible in this
family. The quick run covers 24,564 bitwise short prefixes and
128 complete controls with a separate trailing bit. It compares
the final suffix to the one-shot decoder or to the known suffix.
The proofs cover the tables themselves.

[The workload run](Data/Fine.csv) uses the two maximum headers
at two packet widths. A separate split inside the first category
leaves exactly 23 unread bits. The price bound can substantially
overestimate the actual calls. At w = 24, the 585,757 bound
covers 412,701 ordinary and 549,917 extended successes. With
1,024-bit packets the ordinary header saves a total of 5,560
bits for retry. At w = 3,592 the same header saves 2,748,543
bits and needs only 18,190 successful calls. With 32,768-bit
packets, w = 512 beats w = 24 on both headers by saving
the same bits with fewer reads. The frontier column compares
the eight selected policies per header and packet width on
actual hits, peak saved input and total saved input. Equal
points remain. It is not an exhaustive empirical frontier
over the other 120 assignments.

## Handoff

Maintain separate limits for unread input and decoded state.
The finer reader can own a partial width accumulator,
repetition and Kraft state, completed trees, map records
and caller state simultaneously. The retained-bit certificate
excludes those objects. The caller can freeze the seven choices
at the start of the header. Keep the selected w through all
refills. In a direct port, explicit phase and index fields can
replace closures. Do not move the packet pointer on a failed
elementary read. Validate a distance tree as soon as it completes.
Whole-input speculative parsing is a separate scheduling choice.
This component alone establishes no full-stream latency bound.
