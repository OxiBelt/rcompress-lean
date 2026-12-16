# How many bytes and edits must one batch accommodate

[HorizonWork](../RCompress/Formats/Zstd/Templates/Schedule/HorizonWork.lean) derives the input bound from chunk lengths and the batch count. It then charges one patch for each active origin. Since activity depends on each job alone, summing these charges over the batches gives exactly the full-planner count. Restarting an array still has an independent initialization cost.

An implementation with reference sharing can retain one suffix node per active extension and release its batch after rendering, assuming it keeps the installed origin independently. The proved bound on marks concerns a selected path. It excludes input containers, working arrays, temporary proposals, garbage collection and buffered output. The reference list driver retains full inputs.

[KQHorizonStudy](../KQHorizonStudy.lean) records observed batch peaks separately from aggregate writes in [KQHorizon](Data/KQHorizon.csv). Reproduce with `lake exe KQHorizonStudy | cmp - Research/Data/KQHorizon.csv`.
