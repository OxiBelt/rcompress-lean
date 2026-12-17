# Dictionary-aware wrapped inversion

[GrowthDictionaries](../RCompress/Algorithms/Reservation/GrowthDictionaries.lean) combines the zlib wrapper theorem with the [scheduled decoder](ReservationZlibRead.md). Its positive result is conditional on the complete raw body having a valid expansion from the exact preset. This is distinct from inferring a unique dictionary from an identifier, which is generally impossible.

[NYPresetStudy](../Experiments/NYPresetStudy.lean) begins the body with a copy at each of eleven selected distances, then includes a literal and further overlapping matches in [NYPreset](Data/NYPreset.csv). The result is 283 bytes. The prefix form leaves a two-byte sentinel unread. Whole-input decoding requires sufficient credit and the original supplied dictionary. Reproduce with `lake exe ScheduledWrapStudy NYPreset | cmp - Research/Data/NYPreset.csv`.
