# A linear Pareto scan for actual placement scores

The [candidate vector](ContainerPlacementVector.md) orders
positions from the end toward the beginning. Its left header
weight decreases weakly. Its right weight increases weakly.
The peak comparison queue is their maximum. These facts give
a specific way to split the input required by the
[two-sided comparison](ContainerTradeDuality.md).

[PlacementWings](../RCompress/Formats/Container/PlacementWings.lean)
assigns equality to the side with left weight at most the right.
Once this condition holds it holds for the rest of the input.
That suffix already runs from the crossing toward earlier
positions. Project availability onto the first coordinate
and file length onto the third. Reverse the remaining prefix,
which now runs from the crossing toward later positions, and
retain its original coordinates.

## Proof and algorithm costs

Both lists now have rising queue cost, and each has the
required order of differences. Every member of the earlier
list precedes every member of the later list in the original
physical inequality. These statements include equal queue
weights from padding. The proof of `divide` establishes the
exact hypotheses for both scans. The theorem `fast` gives
list equality to the all-pairs filter. It preserves both
multiplicity and query order, even when some positions are
inadmissible.

For K surviving structural cuts, the combined scan costs at
most 2(K−1) queue-head tests with natural subtraction, K
admitted opponents and 5K lexicographic comparison slots.
Splitting and orienting the segments also require linear
traversals. The theorem does not price construction of
candidate scores or wire materialization. The implementation
uses lists. In a later port use opposing cursors into one
array, retaining the original output order.

## Evidence

[TWingStudy](../TWingStudy.lean) compares all candidate
identifiers and costs with the quadratic oracle on 33
structural workloads. Over 6,240 positions it retained
2,491 frontier rows. The sum of the unordered workload
results is descriptive only. Each selection runs separately.
In the 1,024-chunk fixture without padding, the 1,025 cuts
produce 513 survivors, 2,048 head tests and 5,125 key slots.
A full ordered pair grid has 1,050,625 pairs. These counts
refer to different operations. The baseline may short circuit.

The largest workloads include synthetic repeated metadata
to exercise address fields. They are used for structural
pricing and need not meet resource-level repeat rules.
Replay [the complete results](Data/TWing.csv) with
`lake exe TWingStudy | cmp - Research/Data/TWing.csv`.
