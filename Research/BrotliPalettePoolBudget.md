# Bounding retained bytes after all binding aliases

[PooledCharge](../RCompress/Formats/Brotli/Snapshots/PooledCharge.lean) sums per-row inequalities over all lengths and all source names. The pool projection identifies the same prefix demands as the earlier slot ledger. Its proof already accounts for clipping and repeated references. The guarded constructor supplies the required per-row hypothesis for any choice rule.

The bound concerns retained payload in the banks. A universal ordinal table, if used, is counted separately once. Row headers, allocator slack, raw words, transformation arrays and temporary construction buffers remain outside this figure. In particular retaining the raw and final candidate simultaneously can increase peak space.

[MKLedgerStudy](../Experiments/MKLedgerStudy.lean) uses the 64-binding example for 44 combinations of layout and cap in [MKLedger](Data/MKLedger.csv). The unpooled raw reference at full coverage would take 6,914,048 mask bytes. It is deliberately a high-alias workload. Reproduce with `lake exe PaletteSharingStudy MKLedger | cmp - Research/Data/MKLedger.csv`.
