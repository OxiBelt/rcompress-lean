# Compile constant results and length-guarded lookups

[GatedPlan](../RCompress/Formats/Shared/Search/GatedPlan.lean) distinguishes two prepared records. A constant page stores the exact output and optional minimum ID. A lookup page stores the required total length and the previously verified plan. The query passes the known target extent separately, so one traversal can serve all checks.

The equality theorem uses the actual target length. Keep cached lengths synchronized with the bytes when porting this interface. A wrong supplied extent could spuriously bypass a valid query.

[LXGateStudy](../Experiments/LXGateStudy.lean) records the checks in [LXGate](Data/LXGate.csv). Reproduce with `lake exe BrotliLengthsStudy LXGate | cmp - Research/Data/LXGate.csv`.
