# Reuse one cached price for all copies in a band

[LearnedFeeIndex](../RCompress/Formats/Deflate/Learned/LearnedFeeIndex.lean) constructs a table once per group, searches the unique
field list for each original token and reuses its charge. The
membership theorem rules out the default index case on an actual
edge. The proof applies to the full ordered list and any supplied
suffix lookup.

The size lower bound assumes one explicitly represented element
per different field key. A formula, a compressed representation
or an index over equal final prices can use different storage.
The reference code uses linear key search and is intended to
specify one possible future direct mapping.

[JFeeIndexStudy](../JFeeIndexStudy.lean) uses 96 zero history bytes, nine source bytes and a
synthetic singleton suffix to isolate substitution. At depth
sixteen the dense book uses 224 keys for 448 proposals. At depth
96 all 28 groups have more proposals than keys. Reproduce
[JFeeIndex](Data/JFeeIndex.csv) with `lake exe JFeeIndexStudy | cmp - Research/Data/JFeeIndex.csv`. No claim about reachability of every synthetic
suffix is required by the equality.
