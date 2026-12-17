# A lower bound on every fixed copy

[ProbeLower](../RCompress/Formats/Zlib/Preset/ProbeLower.lean) uses the minimum seven-bit fixed literal or length code and nonnegative extra widths. Length three attains seven bits and no length extras. The distance cost is identical at the fixed distance. The framing lemma adds the three-bit tag and the mandatory seven-bit end marker exactly once.

For one copy step, the reach bound permits replacing its history by any other history with the same retained suffix. The proof uses the copy relation restricted to that distance. Literals require no history. Distance one with the highest overlap obeys the same bound.

[NACostStudy](../Experiments/NACostStudy.lean) checks individual bit counts against the emitter, including the last two length bands. [NACost](Data/NACost.csv) reports extrema over the complete length alphabet at each sampled distance. Reproduce with `lake exe PresetReachStudy NACost | cmp - Research/Data/NACost.csv`.
