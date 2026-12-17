# Why displacement alone never skips another token

[ScanBarrier](../RCompress/Algorithms/Checkpoint/ScanBarrier.lean) exhibits the missing dependency. A positive retained length k forces k+output ≤ r ≤ w. Every nonempty step emits at least one byte, so before the last token the shifted cursor still lies below w. Both scans must inspect every token. For zero k they are identical. Only the insertion component can improve.

[NFNoScanStudy](../Experiments/NFNoScanStudy.lean) compares the real offset to a control passing r directly. The control in [NFNoScan](Data/NFNoScan.csv) would incorrectly assume that the final visible prefix already consisted entirely of prior history. That erases some required initial bytes. Treat its apparent wins solely as a warning about experimental design. Reproduce with `lake exe CheckpointScanStudy NFNoScan | cmp - Research/Data/NFNoScan.csv`.
