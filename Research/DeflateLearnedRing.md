# Execute the learned parser with captured prices

[LearnedRing](../RCompress/Formats/Deflate/Learned/LearnedRing.lean) captures a function from tokens to bounded charges before the
backward loop starts. It processes source positions in decreasing
order, reading the suffix at the relative age given by the token
length. At the last position a single empty label initializes the
recurrence. Final closure accounts for the header and end code once.

The [per-edge identity](DeflateLearnedFused.md) lifts through ordered
concatenation and pruning to the complete row. Induction over ring
updates now proves equality of both stores. Having an equivalent
store at an undersized capacity would leave both searches incomplete.
The public request uses the already proved sufficient slots.

[JHoistStudy](../JHoistStudy.lean) crosses three preset lengths, five books and 65 request
configurations with changing width, allowance, depth, bucket count
and source length. Each packed layout must return the entire
baseline solution list, in order. For the 640 nonempty searches
it checks the emitted raw streams and byte ceilings. Reproduce
[JHoist](Data/JHoist.csv) with `lake exe JHoistStudy | cmp - Research/Data/JHoist.csv`. The storage bounds for the lookup tables and
for ring positions do not bound the sum of witness lengths.
