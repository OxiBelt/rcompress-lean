# All oversized indices share the last path

[WorstRejection](../RCompress/Formats/Brotli/Snapshots/WorstRejection.lean) starts from the final legal ordinal and adds an arbitrary nonnegative displacement. Earlier branches still fail their interval tests. At the last child the original residual was that child's final legal ordinal, and the displacement survives subtraction unchanged. Positivity of all real mask masses keeps this reasoning valid. It need not hold with arbitrary zero-width trailing entries.

Iteration proves equality of the full counter paths and of the weight-read counts. The terminal residual still detects an invalid input. An independent upper bound for all attempted indices follows from the more general simulation theorem, which needs no sound weight premise for that cost inequality.

[MJGuardStudy](../Experiments/MJGuardStudy.lean) compares every state in the trajectory for seven displacements per state and length in [MJGuard](Data/MJGuard.csv). Slack is the difference between the unconditional maximum and the rejected-input charge. Reproduce with `lake exe MaskPeakStudy MJGuard | cmp - Research/Data/MJGuard.csv`.
