# Additive periods of the maximum-cost recurrence

[StablePeaks](../RCompress/Formats/Brotli/Snapshots/StablePeaks.lean) uses the fixed successor sets after the third suffix byte. Adding a common increment to all child continuation values adds exactly that increment to their maximum because every state has a child. Thus agreement at one pair of rows propagates under any further common number of steps.

The proof evaluates the two starting identities over the twelve indices in the kernel and propagates them by induction. The increments refer to the given edge ordering and rank representation. A different ordering can alter the maximum charge without changing the number of possible masks.

[MJSlowStudy](../Experiments/MJSlowStudy.lean) builds an independent row history and checks all state agreements in [MJSlow](Data/MJSlow.csv). It also explicitly requires the proposed earlier starting point to fail. The encoder flag distinguishes the two period experiments. Reproduce with `lake exe MaskCostStudy MJSlow | cmp - Research/Data/MJSlow.csv`.
