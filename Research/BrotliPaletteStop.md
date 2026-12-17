# The first unsatisfied insertion

[EarlyStop](../RCompress/Formats/Brotli/Snapshots/EarlyStop.lean) uses prefix induction to identify where the option-valued fold first returns failure. The attempted value is absent and the pre-insertion table is full. Adding that value in an unbounded model would increase the support to exactly one more than the cap. Since support cannot shrink under suffix extension, completing the table at the same cap is impossible.

Only the discovery scan stops. A raw-mask fallback still needs the entire row. If classification was eager, the input stamps may already have been constructed, as in the current composed implementation. A streaming port must account for retaining the original words or replaying them.

[MKStopStudy](../Experiments/MKStopStudy.lean) locates the first bad prefix by reevaluating every shorter prefix and cross-checks both support sizes at that edge. The seen and skipped columns in [MKStop](Data/MKStop.csv) count only failing traces. Reproduce with `lake exe PaletteDiscoveryStudy MKStop | cmp - Research/Data/MKStop.csv`.
