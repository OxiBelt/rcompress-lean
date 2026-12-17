# Short-block substitution through all block types

[BoundedCopy](../RCompress/Formats/Zlib/Preset/BoundedCopy.lean) splits the fixed token cost into head and remainder. Each still fits the original upper bound after discarding nonnegative costs. Equal retained suffixes remain equal after appending the same produced bytes, so history transfer iterates through the token list.

For fewer than five input bytes the dynamic case is impossible. Even the broad tree rule requires at least 47 bits for the [dynamic declaration](../RCompress/Cost/HeaderFloor.lean). Stored output ignores history. From five bytes onward the tier already covers the full effective DEFLATE window and the existing whole-block trim proof suffices.

[NAStepStudy](../Experiments/NAStepStudy.lean) compares standalone fixed, empty fixed then fixed, empty stored then fixed and dense dynamic cases. [NAStep](Data/NAStep.csv) verifies that both original and shortened histories produce the same successful result and suffix. Reproduce with `lake exe PresetReachStudy NAStep | cmp - Research/Data/NAStep.csv`.
