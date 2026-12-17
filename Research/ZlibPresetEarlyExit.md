# An absorbing conflict state

[AnswerReduction](../RCompress/Formats/Zlib/Preset/AnswerReduction.lean) proves an accumulator invariant for an arbitrary already summarized predicate. Adding a result extends this predicate by one optional value. If the accumulator already exhibits two different witnesses, adding the whole remainder cannot remove either. This is the only unconditional early exit during direct evaluation.

A sole successful prefix is insufficient to return that value. Later inputs can invalidate uniqueness. The implementation retains the first distinct output and at most one new result for comparison. The work to produce an individual result is outside the candidate-count experiment.

[NCFoldStudy](../Experiments/NCFoldStudy.lean) compares the early reducer with the complete fold and both list directions. [NCFold](Data/NCFold.csv) counts model invocations, excluding workspace allocation and byte equality costs. Reproduce with `lake exe CatalogueReferenceStudy NCFold | cmp - Research/Data/NCFold.csv`.
