# Exact reduction over a matching identifier bucket

[CandidateScan](../RCompress/Formats/Zlib/Preset/CandidateScan.lean) pulls a successful image lookup back to an allowed dictionary and its original identifier. The cached reader theorem then supplies the exact payload relation. The reverse direction constructs the matching frozen entry from an existential permitted dictionary. This proves equality for absence, unique value and ambiguity.

For a bucket of size N the path tries at most N decodes. There is no additional decode with no dictionary once FDICT is known to be set. A deterministic index returning a single arbitrary duplicate could lose a distinct successful output.

[NCRefStudy](../Experiments/NCRefStudy.lean) includes empty catalogues, repeated matching IDs, three windows, three credits and malformed or truncated payloads. [NCRef](Data/NCRef.csv) retains the candidate count and the observed result. Reproduce with `lake exe CatalogueReferenceStudy NCRef | cmp - Research/Data/NCRef.csv`.
