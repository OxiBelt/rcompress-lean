# A sparse word directory with a byte charge

[WordDirectory](../RCompress/Formats/Shared/Search/WordDirectory.lean) charges the exact stored byte length per distinct key multiplied by the map size. The projected length is constant within a family and base length. Each entry still needs a bounded phase and position plus dictionary implementation overhead. A projected string of length zero can have a live position.

[LWTableStudy](../Experiments/LWTableStudy.lean) reports five projections per source length in [LWTable](Data/LWTable.csv). Both shift modes preserve source information and all built-in words have distinct keys within their length. Ferment and omission can save space by merging values, with the earliest index retained. Building a directory per class can repeat this cost across affixes. Reproduce with `lake exe BrotliSearchStudy LWTable | cmp - Research/Data/LWTable.csv`.
