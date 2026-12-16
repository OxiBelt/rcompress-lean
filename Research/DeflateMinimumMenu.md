# Six headers are necessary and sufficient

[MinimumMenu](../RCompress/Formats/Deflate/Coupled/MinimumMenu.lean) expresses full coverage by requiring an actual compressed
spelling for each of the 80 positions. The position theorem
also forbids a full menu from accidentally adding further
positions. Combining cardinality with the 15-value limit proves
a lower bound of six. Use the literal selector as the matching
construction.

[KCMinimalStudy](../KCMinimalStudy.lean) materializes the incidence matrix and takes the union
under each six-bit selection mask. [KCMinimal](Data/KCMinimal.csv) gives covered counts,
including the empty and full masks. The objective counts
distinct headers. It does not charge the encoded, expanded
or factored storage of each header. Reproduce with `lake exe KCMinimalStudy | cmp - Research/Data/KCMinimal.csv`.
