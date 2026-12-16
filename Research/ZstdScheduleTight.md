# Uniform source cuts attain the byte bound

[TightHorizon](../RCompress/Formats/Zstd/Templates/Schedule/TightHorizon.lean) proves that flattening the constructed chunks and cutting again at width 38 restores precisely the source list. Grouping into h+1 chunks then restores the adversarial batches. The body equality therefore passes through both real writer entry points without changing the six-byte header.

This rules out saving the additive constant by appealing to regular input cuts. It is still a worst-case result for a specific policy and alphabet family. A change to the terminal tie rule is a distinct algorithm that needs a new analysis.

[KQTightStudy](../KQTightStudy.lean) round-trips the two byte strings and checks each gap in [KQTight](Data/KQTight.csv). Reproduce with `lake exe KQTightStudy | cmp - Research/Data/KQTight.csv`.
