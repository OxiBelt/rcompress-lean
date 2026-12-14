# Indexed completion counts for the joint signature

## Design

The [enumerative lower bound](ZstdClasses.md) uses a branching
recurrence. Evaluate a whole budget axis in one packed natural,
then store each successive *prefix* sum. Ten rows of 255 cells
suffice. Each cell consists of 255 digits, each 80 bits.
[PackedCounts](../RCompress/Prefix/PackedCounts.lean) constructs
the table in dependency order and proves that the price before
child a equals the exact sum of the a earlier intervals. For a
positive child, extract the digit for remaining budget b from
cell a−1 of the row indexed by the remaining number of decisions
after this one. At a=0 the price is always zero.

* For encoding, recover the ten open-node populations of the
  input book. At each level add the price before the chosen
  child to a running ordinal and decrease the budget by the
  population. One lookup per positive population.
* For decoding, search from zero through the smaller of twice
  the parent count and the budget. Round the midpoint up.
  Move the lower endpoint to this midpoint if its price is at
  most the residual ordinal, keeping the price with the endpoint.
  Otherwise lower the upper endpoint to one before the midpoint.
  On convergence subtract the saved price and descend. Retaining
  this endpoint price avoids a final lookup. Reject an unused key
  before searching.

[IntervalSelect](../RCompress/Prefix/IntervalSelect.lean) proves
the eight-step interval bound and the selected child and residual.
[ProfileCode](../RCompress/Prefix/ProfileCode.lean) proves equality
to the recursive rank and inverse for every admissible input.
The recovered row is exact, so it can immediately supply the
[width reader](ZstdWidth.md). Pair budget 254 with limit
43,439,245,624 for unrestricted wire books. Pair budget 127
with limit 3,105,072,736 for directly representable books.
The caller supplies a matching pair and validates the book
before saving. There is no provision for decoding symbols
from an ordinal alone.

## Cost and negative result

[ProfileCost](../RCompress/Cost/ProfileCost.lean) establishes
the logical table dimensions, the 20,400-bit cell bound and
at most 80 comparison probes in a ten-level extraction. Charge
the table at its dense payload size of 52,020,000 bits with
no padding, pointers, row metadata, reconstruction work or
temporary buffers. Against seven-byte signatures, dense 36-bit
keys save 20 bits each. Under those assumptions storage breaks
even only at 2,601,000 keys. This table is a poor default for
short collections. Lean arbitrary-precision extraction may
touch more than one word. An indexed layout with fixed strides
would have different addressing and alignment costs.

## Evidence

`lake exe ZCacheStudy` reproduces the
[lookup distributions](Data/ZCache.csv). Each population
uses the first four, last four and 10,000 evenly spaced
interior ordinals, with exact rank reversal, row reconstruction,
unused-key rejection and wire checks at the ends. The first
sampling draft overshot the domain. The mismatch at 3,105,072,736
identified the off-by-three displacement in the interior grid.
The corrected grid uses `floor(j × limit / 10001)` for j
from 1 through 10,000. Both first invalid ordinals are tested
separately.

| Family | Rank reads | Inverse reads | Observed maximum inverse |
| --- | ---: | ---: | ---: |
| Direct | 99,241 | 399,903 | 46 |
| All | 99,720 | 457,148 | 52 |

The observed maximum is a sample statistic. The proof supplies
the conservative worst-case limit above. No timing claim follows.
A smaller implementation can omit the final row, clip the
reachable population by depth and narrow the stored counts.
