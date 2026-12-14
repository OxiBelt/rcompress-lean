# Minimum contiguous prefix for a directory charge

[ChargeQuestion](../RCompress/Cost/ChargeQuestion.lean)
formalizes the observation. The caller sees the total
remaining region length and at most k consecutive bytes
starting at the next entry. The entry must admit complete
copied-header interpretation. Its following bytes can be
arbitrary. Return both the output charge and the exact
entry length to advance. The decoder is otherwise arbitrary.

The [general prefix](ContainerChargePrefix.md) suffices
with k = 38. [RawCharge](../RCompress/Cost/RawCharge.lean)
shows k = 27 suffices under a raw-only promise. The type
and codec need not be read when that information is known.
The variable widths and counts in L+t−C are available
after the two leading integers and the first varint of
the copy.

## Lower bounds

[ChargePairs](../RCompress/Experiments/ChargePairs.lean)
builds equal-length witnesses using nine-byte varints
throughout. The offset is five and both content headers
are leading metadata.

- With a Brotli codec the declared uncompressed length
  follows the first three integers and two tags. Set it to
  zero or 2^56. The copies have identical lengths and all
  but the final byte of this integer agree. The first 37
  bytes of the entries coincide.
- For raw, vary the original chunk length between 2 and
  2+2^56. All copied header widths agree. Only the last
  length byte can distinguish the charges in the first
  27 bytes.

[ChargeMinimum](../RCompress/Cost/ChargeMinimum.lean)
uses these collisions to prove the necessary and sufficient
prefix length in each case. The witnesses are entries,
with **declared** sizes. No giant body is allocated.
They need not occur in decodable archives. A smaller
domain, a cap on permissible declarations, a query
that only compares against one fixed threshold, or a
different set of random-access probes could change
the result.

## Reproduction

Run `lake exe CMinimumStudy` for the
[width sweep](Data/CMinimum.csv). It varies the two
leading widths and the original chunk length from one
through nine. In compressed tests it also varies the
declared-size width. All 6,561 compressed pairs and
729 raw pairs gave the expected common prefix and
different final digit. Full interpretation, the general
query and the specialized raw query where applicable
recovered the correct strides and charges.
