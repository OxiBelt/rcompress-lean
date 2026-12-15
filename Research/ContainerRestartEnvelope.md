# Pricing the policy and run count

The [prepared writer](ContainerPreparedRestart.md)
assumes a shared cap, depth and run count. [TileEnvelope](../RCompress/Formats/Container/TileEnvelope.lean)
moves that information into an internal checkpoint
header. This format stores research state alongside
a container implementation. It is not an additional
Shared Brotli wire element.

## Fields

The first seven bits hold the actual extent cap
from 4 through 103. Another seven hold the depth
minus one, allowing depths 1 through 128. Then
write the run count using w bits. All fields are
low bit first. Both parties must agree on w.
For the experimental w = 18 profile, the header
is 32 bits and represents up to 262,143 runs.
The width remains a parameter of the theorem.

Reject reserved caps or a count that cannot be
represented. An empty source has no runs. Even
if the tag width is zero, a known count determines
the loop bound. A decoder should check that count
against its resource limit before allocating
any output or scheduling independent tasks.

## Refinement

The accepted-stream theorem recovers the policy,
every admitted run and the exact remaining bits.
The writer therefore round-trips all inputs it
accepts. There can be no more runs than nonempty
groups, and no more groups than variable bytes
of extent. The proof uses that condition only as
a sufficient bound. Longer sources can still fit
when they have fewer runs. At fixed w, depth and
cap the same header price is added to every
plan, preserving the minimum-cost subdivision.
It does not cover additional byte alignment.

## Checks

[TEnvelopeStudy](../TEnvelopeStudy.lean) tests all 16,384 raw policy fields at nine
count widths including zero and 63. Each has 12,800
valid combinations and 3,584 reserved values.
Of 1,440 framing cases, 221 refuse an unrepresentable
run count. The 1,219 written streams round-trip
with trailing bits and reject one-bit truncation.

Replay [TEnvelope](Data/TEnvelope.csv) with `lake exe TEnvelopeStudy | cmp - Research/Data/TEnvelope.csv`.
