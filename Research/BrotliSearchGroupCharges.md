# Preserve class and rank counts while regrouping

[FixedClassCharge](../RCompress/Formats/Shared/Search/Share/FixedClassCharge.lean) transposes an indicator sum over families and jobs. Each job has exactly one matching family, so its entire fee appears once. This remains true for repeated charges in different rows. A separate setup fee can now be attached to each active family.

The projection counts in [LYOnce](Data/LYOnce.csv) from [LYOnceStudy](../Experiments/LYOnceStudy.lean) exclude fully omitted cores. The chargedBytes column is a sum over input entries before duplicate projection keys have been merged. It is distinct from retained string bytes. Reproduce with `lake exe BrotliSharingStudy LYOnce | cmp - Research/Data/LYOnce.csv`.
