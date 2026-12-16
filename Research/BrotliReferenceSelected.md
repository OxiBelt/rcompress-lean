# Full bindings force custom words and recipes

[FullPopulation](../RCompress/Formats/Brotli/Reference/FullPopulation.lean) follows each binding through the actual compiler. An index at the stored table count selects the built-in source. Its word count is too small and the standard transform bank has only 121 entries. Hence both requested indices must resolve to stored data for a full binding.

Retain this check when changing dictionary dispatch. The proof requires the fallback semantics at equality and the valid upper bounds on indices, together with array lookup into the expanded tables.

[LVWordsStudy](../LVWordsStudy.lean) records the checks in [LVWords](Data/LVWords.csv). Reproduce with `lake exe LVWordsStudy | cmp - Research/Data/LVWords.csv`.
