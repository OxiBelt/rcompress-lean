# All exit prices from one forward pass

[DualLedger](../RCompress/Formats/Zstd/Templates/Schedule/Robust/DualLedger.lean) exploits the direction of the original backward solver. For the job list reverse(J) followed by a probe, its internal reversal visits the probe first and then J in source order. The active extensions, shared update and private patches are unchanged.

This permits recording the literal extrema and block prices once per arriving job, with no explicit reversal of the source. The actual literal bytes must still be replayable until the commitment. Peak memory includes input, the ledger and shared log nodes. A second pass over candidate origins may be needed at the cut.

[KRScanStudy](../KRScanStudy.lean) checks relative benefits and full ticket equality in [KRScan](Data/KRScan.csv). Reproduce with `lake exe KRScanStudy | cmp - Research/Data/KRScan.csv`.
