# When two supplied presets are interchangeable

[HeaderReplacement](../RCompress/Formats/Zlib/Preset/HeaderReplacement.lean) applies the raw implication on exactly the payload left after both four-byte fields. All constraints on the frame and the output remain unchanged. Equality in the reverse direction uses symmetry of both the identifier and the retained suffix. Bare frames ignore any supplied dictionary regardless of its bytes.

A long shared suffix is not enough by itself. Both complete identifiers must match. Conversely, two presets may be distinct outside the visible suffix and have the same full ID. Rejecting every distinct representation could discard a harmless substitution. The API must still respect the enclosing format's permitted dictionary set.

[NASwapStudy](../Experiments/NASwapStudy.lean) checks all legitimate combinations of window, hint, check field and preset flag. See [NASwap](Data/NASwap.csv). Reproduce with `lake exe PresetEquivalenceStudy NASwap | cmp - Research/Data/NASwap.csv`.
