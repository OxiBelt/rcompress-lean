# The exact budgeted zlib substitution test

[PresetSeparation](../RCompress/Formats/Zlib/Preset/PresetSeparation.lean) combines the empty-message identifier witness and the raw distinguishing words. For total cap b+10 and output cap k, use zero visible positions when k < 3. At higher credit the visible history is the first 0, 16, 4,096 or 32,768 positions backward according to b, clipped by the advertised window. Check the full identifier separately once b ≥ 2.

This is a theorem about universal agreement on the admitted input set. It does not permit a decoder to infer a smaller cap from an arbitrary unread suffix or to declare one particular message ambiguous merely because the universal test failed. The known-message inspector has a different purpose.

[NAWrapStudy](../Experiments/NAWrapStudy.lean) checks candidate histories on a small explicit set including empty and directional probe files. [NAWrap](Data/NAWrap.csv) retains both equal and differing outcomes. The universal statement is proved independently of the experiment. Reproduce with `lake exe PresetEquivalenceStudy NAWrap | cmp - Research/Data/NAWrap.csv`.
