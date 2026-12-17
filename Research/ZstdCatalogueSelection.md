# Default selection without fallback on a named miss

[ResolutionSpec](../RCompress/Formats/Zstd/Catalogue/ResolutionSpec.lean) defines resolution by an explicit source witness or by the absence of a default and a query at zero. The same source can be installed as an explicit default and as a named entry. Local arrangements may also choose independent entries for those two roles. Neither role implies the other.

[NHResolveStudy](../Experiments/NHResolveStudy.lean) checks content length as well as ID in [NHResolve](Data/NHResolve.csv). In particular a default whose internal number is 13 alone cannot satisfy a query for slot 13. A missing nonzero query must fail even when an implicit source could happen to decode the current blocks. Reproduce with `lake exe CatalogueInstallStudy NHResolve | cmp - Research/Data/NHResolve.csv`.
