# Three probes for validation and a sharp size threshold

The [four-byte minimum](GzipExtraIndex.md) assumes
a complete directory. A validator reporting only
whether the subfield sequence is structurally valid
can ignore the first identifier byte. [GFlagModel](../RCompress/Formats/Gzip/GFlagModel.lean) reads
the nonreserved second identifier and both payload
length bytes, then skips the data. The array reader
agrees with the full sequence parser on exact region
acceptance. Its model charges three probes where
directory reconstruction charges four, also on
unsuccessful scans. Hence at most 3⌊n/4⌋ probes
for n bytes.

## Can a certificate omit another position?

[SubfieldValidation](../RCompress/Formats/Gzip/SubfieldValidation.lean) studies a valid instance and the sets of
positions that force acceptance under every
length-preserving change elsewhere. A second
identifier is essential. Changing an unobserved
low length byte may create a different landing
position. To force the altered continuation too,
other positions must then be known. The proof
charges one such observation in place of the
low byte, without counting it for another record.

If fewer than 65,284 bytes remain, the largest
possible high byte would put the next record beyond
the region. The high byte must be observed in that
case. Earlier records may avoid this charge.
Since a region contains at most 65,535 bytes and
each record consumes at least four, at most 63
charges can be lost. For a valid input the ordinary
reader therefore spends at most the size of any
forcing set plus 63. Below the threshold it is
optimal. No claim is made here about minimizing
reads on invalid input.

## Negative controls and replay

[GFlagStudy](../GFlagStudy.lean) exercises all 256 replacements at each byte
of 69 small layouts. Among 218,880 trials, 73,488
are rejected. Modeled reads total 1,298,577 versus
1,731,436 for the descriptor path. [GHighStudy](../GHighStudy.lean) uses
a recursive oracle which checks every length choice
consistent with a proposed set of observations.
Of 979,185 masks, 16,251 force acceptance. The
minimum sizes sum to 432 across layouts.

Use the three-probe path for structural validation
only. Returning identifiers or computing a full
header checksum needs additional information.
Replay [GFlag](Data/GFlag.csv) with `lake exe GFlagStudy | cmp - Research/Data/GFlag.csv` and [GHigh](Data/GHigh.csv) with `lake exe GHighStudy | cmp - Research/Data/GHigh.csv`.
