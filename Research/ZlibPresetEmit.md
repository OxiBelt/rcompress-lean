# An executable shortest-file constructor

[SeparatorWriter](../RCompress/Formats/Zlib/Preset/SeparatorWriter.lean) performs one pair comparison. On an identifier mismatch use the left dictionary's empty word. Otherwise consult the first differing position and output cap. When the left history is too short, the right side necessarily supplies a byte. Serialize the selected single match and its three-byte result, preserving the supplied two-byte header.

The returned value is the file body. Prepend the validated FDICT header for use as a complete zlib input. The witness says two dictionary choices are observably different. The application still supplies its intended preset explicitly.

[NABuildStudy](../Experiments/NABuildStudy.lean) includes equal-ID pairs, differently sized histories, the same history on both sides and mismatched IDs. [NABuild](Data/NABuild.csv) records acceptance separately for each orientation. Reproduce with `lake exe PresetWitnessStudy NABuild | cmp - Research/Data/NABuild.csv`.
