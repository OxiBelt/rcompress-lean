# The access cost of smaller directories

[EndpointFrontier](../RCompress/Formats/Brotli/Snapshots/Pages/EndpointFrontier.lean) charges the merged header window once, the live label field if nonzero, and the representative field. A pair of endpoints occupies one contiguous window but needs two field extractions. An initial endpoint uses only one. The four coordinates permit a wider but cheaper-to-query alternative to remain on the frontier.

This model counts logical ranges and bytes read separately, without assuming physical load size, hit rates or native throughput. A compiled dictionary's amortization over queries is a separate decision. A full traversal by a reader retaining the current header could cost fewer probes.

[MLFrontStudy](../Experiments/MLFrontStudy.lean) uses no reads, one full pass, 128 first-position reads and 128 strided reads. Every case retains its own row and workload in [MLFront](Data/MLFront.csv). The unpaged option appeared in 59 surviving entries on the full pass and 59 on the strided profile. Reproduce with `lake exe LabelLookupStudy MLFront | cmp - Research/Data/MLFront.csv`.
