# Checked history-aware replay

## Admission and results

[CheckedChoice](../RCompress/Algorithms/Waves/CheckedChoice.lean) separates three outcomes. Refusal means no source expansion
satisfies the limits and output credit. Infeasibility means the
source passes but no allowed independent rewriting and legal
partition meet the fee target. Success includes the [certified
plan](WaveVerifiedChoice.md) and reads its operands at their true
addresses. The effective ceiling is the smaller of the format
window and the caller's allowance.

`accept` proves both directions on the original, overlapping
copy relation. For a menu containing a positive-width mode m,
the full window and credit × fee(m) suffice to recover the
scalar reader exactly. Every byte can use such a mode, and no
legal schedule needs more tasks than output bytes. `scalar`
includes malformed streams, empty inputs and output-credit
failures. This is a token interface. Checksums, entropy trees,
repeat histories and format-specific source constraints belong
to the corresponding adapter.

## Cost and controls

Preflight precedes the expensive price work. The current prototype
materializes a byte operation list during each search probe.
A reconstructed plan also needs the task path. The output credit
bounds logical bytes but does not give an implementation-level
heap cap. Carry the three states across integration so a
resource limit is never reported as an invalid bitstream.

[WReadStudy](../WReadStudy.lean) varies ten parses, five windows, nine credits, six
allowances and nine budgets. It includes zero and unavailable
distances, a too-short copy, a too-long copy and a length of
2⁶⁴ rejected before expansion. All 450 fallback controls agree
with scalar decoding and a length filter. Across 24,300 policy
calls 18,036 are refused, 1,436 are infeasible and 4,828 return
the scalar bytes. Reproduce [WRead](Data/WRead.csv) with `lake exe WReadStudy | cmp - Research/Data/WRead.csv`.
