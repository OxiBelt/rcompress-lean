# An optimal-width packet header reader

The [separating family](GzipHeaderPairBound.md)
rules out fewer than 50 bits. [GScanModel](../RCompress/Formats/Gzip/GScanModel.lean) attains that
width for validating a live gzip header and finding the
unconsumed suffix. It does not copy optional metadata
into the result.

## Staging and packing

After the flag-dependent decisions, retain only a
three-way remaining-string label and a checksum stamp
in the tail state. Pair the label with the remaining
extra count only while needed. Number each phase
independently and use a disjoint sum for the phases.
The proofs identify the scanner with the full header
reader after projecting out metadata and equate
success to a valid header followed by the reported
tail. The packed transition composes across packet
boundaries even when the first call returns unread
bytes.

There are 857,657,741,413,642 numbered waiting codes.
Completion and rejection also fit in 50 bits. Invalid
codes cannot silently resume as a valid waiting state.
The lower bound concerns **width**. This construction
need not minimize the number of states or the cost of
an update. [HeaderResumption](../RCompress/Formats/Gzip/HeaderResumption.lean) repacks the header stage inside a
whole-member processor and proves preservation of
extracted results, including remaining output credit
and unused input. Output credit and body resources
are separate from the 50-bit header code.

## Experiments and handoff

[GScanStudy](../GScanStudy.lean) checks every three-packet partition in its
32-flag test set. Its 15,248 valid, 10,064 truncated
and 114,840 invalid partitions agree with whole input.
[GResumeStudy](../GResumeStudy.lean) checks 6,064 member splits with an empty
intervening packet, exercising bounds, damaged flags,
trailer errors and unread suffixes.

For each generated header and block mode the study
compares nine packet lengths on calls, excess input
before first output, unread bytes and header saves.
Across 99 workload groups, 680 of 891 rows survive.
For flags zero and the fixed block, two-byte packets
are dominated while one-byte and four-byte packets
survive. Reuse a compact saved word at interruption
points. Whether packing after every update is worth
the arithmetic depends on the actual call pattern.

```bash
set -eo pipefail
lake exe GScanStudy | cmp - Research/Data/GScan.csv
lake exe GResumeStudy --oracle | cmp - Research/Data/GResume.txt
lake exe GResumeStudy | cmp - Research/Data/GResume.csv
```
