# Minimum cumulative traffic grows strictly

[ClipPaths](../RCompress/Algorithms/Reservation/ClipPaths.lean) removes allocations whose preceding endpoint already covers the new requirement. At the first retained transition, shrink only the final capacity to the new target. The interval theorem preserves admissibility and every removed slot saves at least one materialization write. This argument applies even when holding and traffic allowances are nonlinear.

[NLClipStudy](../Experiments/NLClipStudy.lean) uses ratios two, three and four and exhausts positive capacity subsets through ceiling fourteen. [NLClip](Data/NLClip.csv) distinguishes the guaranteed linear difference from additional savings due to omitted entire resizes. A first infeasible ceiling excludes all larger ceilings under the same budget function. Reproduce with `lake exe ReservationLimitsStudy NLClip | cmp - Research/Data/NLClip.csv`.
