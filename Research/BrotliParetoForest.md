# Combine all action families without duplicating jobs

[AllProjections](../RCompress/Formats/Shared/Search/Trade/AllProjections.lean) composes family expressions in sequence, assuming separate opening charges. Every job has one action family. A job in two distinct filtered groups would therefore imply equality of their family keys. This proves uniqueness even though the grouping changes job order.

Index the decision by the complete job or by a unique equivalent identifier when implementing a policy. Zipping a regrouped trace with the original transform order would violate this invariant.

[MAAllStudy](../Experiments/MAAllStudy.lean) records the checks in [MAAll](Data/MAAll.csv). Reproduce with `lake exe BrotliChoicesStudy MAAll | cmp - Research/Data/MAAll.csv`.
