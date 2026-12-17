# Share word projections across different affixes

[ProjectClasses](../RCompress/Formats/Shared/Search/Share/ProjectClasses.lean) groups an existing transform partition by the operation on the bare word. Affixes still decide whether a class can contribute and which core it requests. Once the core is fixed, all classes in the family can use a single projected word table. A shifting family is specific to first-only or all-groups execution.

Grouping by complete transform shape had no benefit on the standard bank. Separating the projection exposes a large shared subproblem. The executable list representation filters the jobs once per family, a bounded construction cost that must be included in a port.

[LYGroupStudy](../Experiments/LYGroupStudy.lean) records the checks in [LYGroup](Data/LYGroup.csv). Reproduce with `lake exe BrotliSharingStudy LYGroup | cmp - Research/Data/LYGroup.csv`.
