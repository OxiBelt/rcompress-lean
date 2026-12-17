# Arrange a compatible receiver source

[DefaultChoice](../RCompress/Formats/Zstd/Catalogue/Relabel/DefaultChoice.lean) treats an omitted selector by placing the original source at the default slot without modifying its bytes. A nonzero target changes a raw source's external label or reissues a formatted dictionary with the requested internal label. Installation must succeed under both the original and destination contracts. This requirement includes uniqueness and any applicable public assignment checks.

[NIAliasStudy](../Experiments/NIAliasStudy.lean) runs private test arrangements in [NIAlias](Data/NIAlias.csv). Changing an ID in the frame alone is insufficient. The target must actually install the matching dictionary, and both sides must agree on the new default. Existing frames that depend on an earlier default need to participate in a coordinated rewrite or retain their own context. Reproduce with `lake exe RelabelSeriesStudy NIAlias | cmp - Research/Data/NIAlias.csv`.
