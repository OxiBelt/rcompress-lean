# Directory preflight with only charge prefixes

Use [the 38-byte query](ContainerChargePrefix.md) instead of
reconstructing every row during an early output-budget check.
[HintWalk](../RCompress/Algorithms/HintWalk.lean) checks
the stride, advances the region and spends the indicated
credit. If no byte is left, return the remaining credit.
Stop on failure or the first excessive charge.

## Soundness

[HintGuard](../RCompress/Algorithms/HintGuard.lean) proves
the key one-sided implication. A pass by the complete
[entry-stream guard](ContainerIndexGuard.md) forces a pass
by this probe. Hence for every input, even untrusted,
rejection by the new guard rules out successful extraction.
`fast_eq` establishes equality of the guarded extractor
with ordinary extraction on all inputs. A pass must still
be followed by normal validation. This proof covers both
the 27-byte and 28-byte footer modes. The trailing-padding
profile bypasses the guard.

[HintThreshold](../RCompress/Cost/HintThreshold.lean)
strengthens the claim on files with a valid layout. The
two local checks then always agree. For a fully valid
physical-last archive with a directory they test exactly
the minimum output credit.

[HintCounter](../RCompress/Cost/HintCounter.lean) proves
failure of the converse on arbitrary inputs. A damaged
copy in a directory near the file start can price at zero
even though a complete header cannot be recovered.
This is a reason to compare early refusals, in addition
to the sample bounds.

## Costs

[HintWork](../RCompress/Cost/HintWork.lean) bounds attempts
on B bytes by ⌊(B+4)/5⌋, including malformed suffixes.
On valid sequences the number equals the earlier
[stopping law](ContainerDebit.md). Charge at most 38 bytes
per attempt, plus the fixed footer and framing probes.
This is independent of the size of every individual
reference list. Requests can overlap. Short entries can
favor the earlier 18-byte starting sample, while long
ones favor skipping the rest of the header altogether.

Run `lake exe CQuickStudy`. For each footer mode the
[12,800 queries](Data/CQuick.csv) include bit substitutions,
truncations, invalid header copies and multiple credit
thresholds. In the full suffix mode 9,596 were rejected
by the new guard. The shorter footer path refused 9,276.
In **each** mode the price-only check deferred 908
additional failures compared with the full-entry guard.
The final 209 successes per mode matched complete
extraction. This is an observed trade-off on constructed
tests. Do not use the frequencies as a traffic estimate.
