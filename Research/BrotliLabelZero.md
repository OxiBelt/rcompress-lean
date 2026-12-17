# Choosing the zero label

[ConstantRow](../RCompress/Formats/Brotli/Snapshots/Pages/ConstantRow.lean) identifies zero-width label strings with strings of zeros. Searching a nonempty table returns zero exactly for its first element. Pulling that condition back through the page slice gives the criterion on actual masks. A constant page of a different label can still require bits.

The executable shortcut reads the descriptor and returns zero directly when its width is zero, preserving rejection at an absent position. This identifies the representative. Its payload still needs to be loaded unless already available.

[MLWordStudy](../Experiments/MLWordStudy.lean) tries each observed value first and keeps the remaining order consistent in [MLWord](Data/MLWord.csv). The standard data support a useful heuristic but cannot establish optimality outside those rows. Reproduce with `lake exe LabelPagesStudy MLWord | cmp - Research/Data/MLWord.csv`.
