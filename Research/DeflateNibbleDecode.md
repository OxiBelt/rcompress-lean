# Preserve the entire complete-profile stream decoder

[NibbleDecode](../RCompress/Formats/Deflate/Coupled/NibbleDecode.lean) combines [full lead recognition](DeflateNibbleGate.md),
[grammar necessity](DeflateNibbleSuffix.md) and
[scanner inversion](DeflateNibbleInversion.md).
On a lead miss restart the baseline on the original input.
After a confirmed match return the pair result directly,
including failure. Another read on a failed payload is
unnecessary.

With limit k, the lead length plus inspected payload length
on a hit is at most min(input bytes, 13 + floor(k / 2) + 1).
This is a bound on span. Counting actual byte references must
also include candidate probes and any repeated comparisons.
A miss still has baseline cost plus guard work. The theorem
makes no statistical assumption about miss rates.

[KNExecStudy](../KNExecStudy.lean) compares empty, truncated, stored, fixed and matching
dynamic inputs with varying histories in [KNExec](Data/KNExec.csv). The arbitrary
input proof applies beyond these samples. It uses the complete
tree policy and starts at a byte boundary. Reproduce with `lake exe KNExecStudy | cmp - Research/Data/KNExec.csv`.
