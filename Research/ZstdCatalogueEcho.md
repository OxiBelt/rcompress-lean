# Run repeated entropy tables from named dictionaries

[CatalogueEcho](../RCompress/Formats/Zstd/Catalogue/CatalogueEcho.lean) lifts the [dictionary frame construction](DictionaryFrames.md) to any validated store containing the exact formatted file. A single compressed block reuses the supplied sequence tables and repeat distances. The frame proof requires cap at least 131,072, source and command bounds, legal block length and a transmitted command. It uses the existing periodic output relation.

[NHEchoStudy](../Experiments/NHEchoStudy.lean) provisions seven named sources together. It varies distances, output lengths from 3 through 1,024 and both repeat rules in [NHEcho](Data/NHEcho.csv). All entries are private test data. The dictionary remains separate from the ordinary window. Imposing a blanket truncation of dictionary content to the window would require a different proof. Reproduce with `lake exe CatalogueStreamStudy NHEcho | cmp - Research/Data/NHEcho.csv`.
