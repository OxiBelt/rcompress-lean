# An exact opening rule for a shared word table

[OpenOptimum](../RCompress/Formats/Shared/Search/Share/OpenOptimum.lean) compares the least cost without projection to setup plus the least cost with projection available. Every candidate must pay at least one of these two lower bounds. The selected plan attains the smaller one. Its net reduction is the positive part of total credit minus setup.

[LZOptStudy](../Experiments/LZOptStudy.lean) examines every possible number of projected users on identical-fee families in [LZOpt](Data/LZOpt.csv). Charging the entire setup to each class in isolation can prevent a jointly profitable choice. Closing on exact ties saves directory storage when reuse is otherwise unimportant. Reproduce with `lake exe BrotliFileStudy LZOpt | cmp - Research/Data/LZOpt.csv`.
