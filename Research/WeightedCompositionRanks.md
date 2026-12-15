# Rank bounded vectors with unequal coordinate prices

The run-pricing problem produces tuples of nonnegative
counters. Independent fixed-width fields spend bits on many
tuples whose simultaneous growth is impossible. A dense index
for the feasible set can provide a tighter alternative.

[WeightedNumbering](../RCompress/Core/WeightedNumbering.lean)
defines feasibility by debiting the residual budget at each
coordinate and requiring the vector to end at the end of the
price list. It normalizes each weight w to max(1,w). A zero
weight is therefore **not** a free coordinate. Such a coordinate
would need its own cap to keep the domain finite.

## Counting, skipping and inversion

The empty price vector has one completion at any budget.
For a positive first price c and remaining prices W, the
count at budget n is

    C([c] ++ W,n) = C(W,n) + C([c] ++ W,n−c)    if n ≥ c
                  = C(W,n)                     otherwise.

The first term fixes the coordinate to zero. The second
removes one unit from a positive coordinate. For a feasible
choice a, all smaller values together occupy exactly

    C([c] ++ W,n) − C([c] ++ W,n−a c)

indices. Rank adds this skip and recurses on the suffix.
Unrank locates the unique column containing the requested
index, then decodes the suffix at its residual index and
budget. The decrease is strict because prices are positive.
The two inverse laws give a dense numbering, and an
injective competing fixed-capacity encoding needs at least
the same number of records.

## Work and space

Store one row per price suffix, including the empty suffix,
and one count for each budget from zero through N. With k
coordinates there are exactly (k+1)(N+1) stored natural
numbers. `row_read` specifies the reversed budget indexing.
The cached rank calculation requires exactly 2k indexed
reads and proves every relative index is in range under
the feasibility assumptions. Unranking can repeatedly
decrement the budget and does not have the same constant
read count per coordinate. The lookup bound excludes
preparation, list indexing in the reference builder and
the size of each natural-number cell.

For a port, choose the table element size from the largest
count and validate all inputs. The total inverse reduces
out-of-range indices modulo the count. An interchange
decoder must explicitly reject them if unique external
spellings are required. Row offsets must be computed in
a type that fits the whole budget. Avoid allocating a
dense array with one cell per **state**.

## Experiments

[DPoolStudy](../DPoolStudy.lean) enumerates the complete
admissible vectors for budgets through 20 in the test grid.
Larger examples use 129 evenly spaced index probes including
both endpoints. All 5,667 checks compared the forward and
inverse implementations. With seven prices and budget 318,
the table has 2,552 counts. Weights [1,8,9,4,5,6,6] give
1,921,277,606 states. Weights [1,9,10,5,6,7,6] give
923,882,954. They use 31 and 30 bits respectively. These
are counts of the specified envelopes. An envelope need
not be the exact set of valid wire responses.

Replay [the table](Data/DPool.csv) with
`lake exe DPoolStudy | cmp - Research/Data/DPool.csv`.
The bits column reports at least one bit even in a
singleton domain.
