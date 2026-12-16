# Bound every synthesized path and all its prices

Each split removes one key from future availability. [ProbeSavings](../RCompress/Algorithms/Waves/ProbeSavings.lean)
inducts on fuel to bound path length and show that no path
repeats a key. Consequently distinct-key cost has the same
interpretation as charging each step on a generated tree.

The [subset simulation](LZProbeCoverage.md) applies to comparisons
with more general trees. Inclusion preserves the header indicator
and cannot increase the length of the filtered list of individual
keys. Nonnegative prices and subtraction of the same oracle
cost therefore preserve the order. No price-specific parameter
is needed when constructing the covering tree.

[JCostsStudy](../JCostsStudy.lean) compares observed lists with stable duplicate removal,
unit cost and the certificate test on all library paths through
three edges. Reproduce [JCosts](Data/JCosts.csv) with `lake exe JCostsStudy | cmp - Research/Data/JCosts.csv`. These bounds cover
queries at execution time. Generating the whole small-instance
library has a much higher one-time cost.
