# Compiling the agreement of one identifier group

[CompiledGroup](../RCompress/Formats/Zlib/Preset/CompiledGroup.lean) represents a nonempty bucket by its first bounded image, remaining images and the clipped agreement code. The retained alternatives matter because later files can lie outside the universal agreement guarantee. An empty group is explicitly absent.

The reference compiler returns a function from numeric keys to prepared buckets. It specifies the lookup result extensionally. Calling the function in Lean may construct a group on demand. It does not yet prove that such preparation has been amortized over many lookups. A concrete reusable map must supply this same index contract.

[NCGroupStudy](../Experiments/NCGroupStudy.lean) checks every returned member list and the summary answer against the direct group scan. See [NCGroup](Data/NCGroup.csv). Reproduce with `lake exe CatalogueDecisionStudy NCGroup | cmp - Research/Data/NCGroup.csv`.
