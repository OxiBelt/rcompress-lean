# Represent all spellings by one bounded progression

[AliasCardinality](../RCompress/Formats/Brotli/Scalars/AliasCardinality.lean) proves the arithmetic progression is sorted, duplicate-free and contains exactly the admissible indices. The first value is smaller than S. Divisibility of 65536 by S makes the final bound exact without a rounding branch.

Pass the three integers onward or test membership by low bits. An empty result must be represented separately. Blindly using the low bits of a residue in the signed gap would fabricate a match. Only materializing the full progression costs work proportional to its cardinality.

[LSAliasStudy](../LSAliasStudy.lean) records the checks in [LSAlias](Data/LSAlias.csv). Reproduce with `lake exe LSAliasStudy | cmp - Research/Data/LSAlias.csv`.
