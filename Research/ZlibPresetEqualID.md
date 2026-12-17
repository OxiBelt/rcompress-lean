# Realizing every suffix cutoff at equal identifiers

[CutoffFamily](../RCompress/Formats/Zlib/Preset/CutoffFamily.lean) checks equality of the two Adler state components at the end of the short prefixes. The shared suffix then starts from identical states and preserves equality. The byte just before that suffix differs, so any longer visible window separates the pair. Capping agreement at the maximum window realizes every comparison value from zero through 32,768.

This family gives witnesses for all supported thresholds without a stochastic search. It also separates application identity from eligibility for history reuse. A tested pair with enough common suffix may be interchangeable for a bounded decoder even when the original dictionary byte arrays differ.

[NAGenStudy](../Experiments/NAGenStudy.lean) lists the largest compatible advertised exponent, full identifier and first separating wire size for each pair in [NAGen](Data/NAGen.csv). An unavailable exponent is written as na. Reproduce with `lake exe PresetWitnessStudy NAGen | cmp - Research/Data/NAGen.csv`.
