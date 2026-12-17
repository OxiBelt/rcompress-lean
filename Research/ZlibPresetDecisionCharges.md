# Sharp word capacities and rounded payload crossovers

[DecisionStorage](../RCompress/Formats/Zlib/Preset/DecisionStorage.lean) proves both capacities by comparing the exact state counts with word widths. For N decisions the two aligned prices are ceil(N/2) and 4 ceil(N/9). The last padded 32-bit word shifts the crossover well beyond the first full block that saves space.

The frontier column treats the nibble lookup as the cheaper arithmetic path, and dense lookup as requiring a positional division and residue. These are ordinal model choices. The comparison excludes lengths, alignment between allocations and cache effects. The optional layout with a nibble tail and the 64-bit charge are accounting alternatives in the experiment, without corresponding full array implementations here.

[NBRatesStudy](../Experiments/NBRatesStudy.lean) spans all short lengths through 99 and larger boundaries. [NBRates](Data/NBRates.csv) retains the raw prices so other lookup models can be substituted. Reproduce with `lake exe PresetRadixStudy NBRates | cmp - Research/Data/NBRates.csv`.
