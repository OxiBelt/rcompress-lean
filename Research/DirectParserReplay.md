# Joint parser output through a bounded sink

## Deliver the plan

Each [workload solution](DirectPackedSearch.md) includes the
token and code witnesses, its price and enough information
to regenerate the direct tasks. [ParserReplay](../RCompress/Algorithms/Waves/ParserReplay.lean) feeds the selected
maximal operand program to the [bounded consumer](WaveBandExecution.md)
and proves the actual sink state for any byte update and seed.
The [observed lag](WaveIssueLatency.md) is at most w−1, every
token has a recorded decision, and the issue count is exact.
Use the workload ceiling for execution. The actual distance
demand of a particular solution can be smaller.

## One combined checksum state

The example consumer maintains the two Adler sums, the
uncomplemented CRC register and a 32-bit count. `folded` uses
[CRC table equivalence](../RCompress/Checksum/CRC.lean)
and the [Adler relation](../RCompress/Checksum/Adler.lean).
`checks` proves the resulting digests and length modulo 2³²
including empty output. The preset does not contribute to
these output checksums. The wrapper encoders remain responsible
for trailer byte order, preset identification and header policy.

[PDeliveryStudy](../PDeliveryStudy.lean) tests seven widths on six inputs. All 62 selected
plans matched the collected bytes, checksum triple, tag
count and pending limit. Together they use 1,414 tokens
and 666 tasks. The input 123456789 gives decimal digests
152961502 and 3421780262 for Adler and CRC respectively.
Reproduce [PDelivery](Data/PDelivery.csv) with `lake exe PDeliveryStudy | cmp - Research/Data/PDelivery.csv`.
