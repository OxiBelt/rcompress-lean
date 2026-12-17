# A reusable comparison for all CINFO values

[WindowClass](../RCompress/Formats/Zlib/Preset/WindowClass.lean) computes both complete checksums and the clipped suffix-agreement length once per comparison. Subsequent queries use the two scalars. Construction is linear in the original data including checksums, unless the identifiers and suffix positions have already been cached. Store them per preset when a group will be tested often.

The full 32,768 slots are needed only for the largest window and sufficient budgets. Once one comparison passes, no smaller effective history can reveal a new difference. The reverse implication fails for declared windows straddling the first disagreement.

[NAClassStudy](../Experiments/NAClassStudy.lean) varies matching presets, an equal identifier with different content, a changed prefix and a missing prefix. [NAClass](Data/NAClass.csv) gives counts of compatible budgets and complete-window decisions. Reproduce with `lake exe PresetEquivalenceStudy NAClass | cmp - Research/Data/NAClass.csv`.
