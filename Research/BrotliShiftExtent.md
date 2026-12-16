# Stable boundaries despite changing follower classes

[StableTags](../RCompress/Formats/Brotli/Scalars/StableTags.lean) reconstructs a group twice under the same tag, once with its original value and once with the shifted value. The visible leader stays in its class, including the passthrough case.

Mark the true start positions before using a vector rewrite. Reclassifying every follower of the output as if it started a new unit is unsound. The measurements in [LSKeep](Data/LSKeep.csv) from [LSKeepStudy](../LSKeepStudy.lean) illustrate why the invariant must speak about starts. Reproduce with `lake exe LSKeepStudy | cmp - Research/Data/LSKeep.csv`.
