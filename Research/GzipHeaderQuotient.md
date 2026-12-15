# Exactly when a running CRC can shrink

The [continuation language](GzipHeaderStates.md)
supports a different state representation from simply
saving all parser variables. [CClueModel](../RCompress/Formats/Gzip/CClueModel.lean) recovers the
obligations that can be distinguished by suffixes.
A shortest completion alone is inadequate. Two
remaining terminated strings and two arbitrary
bytes both admit a shortest continuation of length
two, yet their languages differ.

## Checksum quotient

[HeaderQuotient](../RCompress/Formats/Gzip/HeaderQuotient.lean) proves the exact equivalence criterion
`exact_iff` for body states with at most two
remaining string fields. The opaque countdown and
phase must agree. If the only work left before
FHCRC is exactly n bytes, keep the low half of
the register after advancing by n bytes with zero
data contribution. For CRC-disabled headers keep
the absence marker. In the fixed phase a projected
value can replace the full register because every
accepted continuation observes it after the same
number of advances.

If an optional string remains, its length can vary.
If a length byte is pending, two length choices
can use the [256-byte inverse](GzipHeaderPending.md).
These probes force equality of full CRC states in
the other CRC-bearing phases. A decoder must not
apply the short representation to them.

## Updating directly

For a chunk of length d ≤ n, XOR the previously
stored projection with the low half of the
zero-initialized chunk CRC advanced by n−d.
The result represents the new running register
at countdown n−d. The jump needs at most 16
levels below 65,536 bytes. A plain CRC update
may use less arithmetic. Projection is principally
a storage option on suspension.

[CClueStudy](../CClueStudy.lean) evaluates 271 shapes per checksum and
string setting and checks byte derivatives.
[CObsStudy](../CObsStudy.lean) compares 3,584 states across 14 countdowns.
The reconstructed representative differs in
3,583 cases. In 56 sampled final-field comparisons
the immediate tags agree. After two more bytes only
one pair still agrees. Continuing beyond the fixed
boundary is a negative control, outside the compression
contract.

Replay [CClue](Data/CClue.csv) with `lake exe CClueStudy | cmp - Research/Data/CClue.csv` and [CObs](Data/CObs.csv) with `lake exe CObsStudy | cmp - Research/Data/CObs.csv`.
