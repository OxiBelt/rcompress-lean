# Select a frontier point once per populated bank

[InstalledRoute](../RCompress/Formats/Shared/Search/Trade/InstalledRoute.lean) passes an already chosen point into a separate installation function. The lookup loop receives only installed records. This avoids a second source of delayed work where computing a Pareto frontier was repeated for each job passed to a curried selector.

The reference uses a list lookup to install each path from the recorded assignments. This construction cost is separate from the logical workload measures. A port can store per-job ordinals to accelerate installation. Inspect the generated boundary again after a compiler or representation change.

[MAAgendaStudy](../Experiments/MAAgendaStudy.lean) records the checks in [MAAgenda](Data/MAAgenda.csv). Reproduce with `lake exe BrotliInstallStudy MAAgenda | cmp - Research/Data/MAAgenda.csv`.
