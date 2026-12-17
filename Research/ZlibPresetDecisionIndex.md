# Nine comparisons per 32-bit word

[DecisionArray](../RCompress/Formats/Zlib/Preset/DecisionArray.lean) builds groups of at most nine entries with the first digit least significant. Every group fits below 2^32. The lookup first tests the original logical length. It indexes the word by quotient and the digit by residue modulo nine, then recovers the requested digit directly.

The structure is an internal result of the verified constructor. A separately received word vector would need validation of the last word, its length and the rank bound. Merely taking each digit modulo eleven would not reject noncanonical high values. Construction retains the source array while producing the packed output.

[NBArrayStudy](../Experiments/NBArrayStudy.lean) checks every present position and twelve extra indices for each length. [NBArray](Data/NBArray.csv) gives the last word and number of unused positions. Reproduce with `lake exe PresetRadixStudy NBArray | cmp - Research/Data/NBArray.csv`.
