# Exact frontier synthesis for choice expressions

[PolicyExpression](../RCompress/Formats/Shared/Search/Trade/PolicyExpression.lean) evaluates a choice by pruning the union of the child frontiers. A series node prunes their Cartesian product. No pruning inside a branch may change the prices in its sibling. This restriction determines where to place the optional setup fee.

The full expression remains available as an independent small-instance enumerator. [MATreeStudy](../Experiments/MATreeStudy.lean) checks every retained trace for original membership and compares every retained cost against the complete enumeration in [MATree](Data/MATree.csv). Reproduce with `lake exe BrotliChoicesStudy MATree | cmp - Research/Data/MATree.csv`.
