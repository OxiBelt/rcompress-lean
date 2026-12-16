# Exact agreement with exhaustive decoder execution

[MatchingOracle](../RCompress/Formats/Brotli/Scalars/MatchingOracle.lean) defines the oracle only by applying the existing byte interpreter and comparing to the target. It has no period, normalized key or arithmetic progression. Equality follows from exact membership and strict increasing order of both lists. It includes all aliases.

The oracle charges 65,536 candidate executions per query. The inverse procedure pays for the source and target walks, key comparison and a constant number of scalar operations. Expanding its answer can still cost 65,536 output entries. [LSCheckStudy](../LSCheckStudy.lean) checks literal list equality in [LSCheck](Data/LSCheck.csv). Reproduce with `lake exe LSCheckStudy | cmp - Research/Data/LSCheck.csv`.
