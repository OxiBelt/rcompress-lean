# Remove all word accesses for a completely omitted stem

[OmissionShortcut](../RCompress/Formats/Shared/Search/OmissionShortcut.lean) relies on a uniform length proof for the source population. A zero-length result is exactly the empty list for every base word. A missing population or missing rank still returns failure. The choice of base index zero then follows from nonnegativity of the local position.

All input-dependent work at query time can be reduced to checking the fixed affixes. Preparing the numeric result still requires a minimum over eligible ranks. A caller who only wants nonempty final blocks can reject an empty full output at the emission stage.

[LXZeroStudy](../Experiments/LXZeroStudy.lean) records the checks in [LXZero](Data/LXZero.csv). Reproduce with `lake exe BrotliLengthsStudy LXZero | cmp - Research/Data/LXZero.csv`.
