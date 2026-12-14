# Exact byte and window frontiers for an unchanged Zstandard body

## Model

A request fixes the body's necessary window floor, the target
cap, actual output count, numerical dictionary ID and checksum
flag. The caller permits any subset of three forms.

| Form | Content size | Window | Regeneration |
| --- | --- | --- | --- |
| Unknown | Absent | Descriptor grid | Multiple segments permitted |
| Counted | Present | Descriptor grid | Multiple segments permitted |
| Segment | Present | Exact output count | One contiguous segment |

[RFC 8878 §3.1.1.1](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.1)
requires single-segment regeneration to be contiguous.
Use `noSegment` if this obligation cannot be accepted.
`preserve` fixes the presence or absence of content size.
Given that the input was validated and its actual count is
unchanged, this also fixes the transmitted count when present.
`anyForm` allows removing or adding the count. Numeric ID zero
may be canonically omitted under the existing resolver policy.
This is not a contract to preserve the original field lengths
or distinguish an explicitly zero ID from absence.

## Derivation

[CompactFields](../RCompress/Formats/Zstd/CompactFields.lean)
proves the least dictionary field length is 0, 1, 2 or 4 bytes
at ID boundaries 0, 256 and 65,536, with 32-bit maximum.
With content size present, a segment of size below 256 takes
one size byte. A counted multi-segment frame below 256 needs
four because zero size *width* means the value is absent and
the two-byte field carries a bias of 256. For either known
form sizes 256 through 65,791 take two bytes, followed by
four or eight according to the 32- and 64-bit limits.
Unknown size does not require the total to fit a size field.

[CanonicalHeader](../RCompress/Formats/Zstd/CanonicalHeader.lean)
combines these choices with the [grid inverse](ZstdGrid.md).
In each form the minimum encoded length and minimum window
are simultaneously attainable whenever that form is feasible.
Even headers accepted with the decoder-ignored bit set are
included in the comparison. A synthesized header always clears it.
The reserved bit remains zero.

[HeaderMenu](../RCompress/Formats/Zstd/HeaderMenu.lean)
proves at most two candidates suffice for all policy subsets.
If absent size is allowed it covers every counted grid header
at the same window with fewer bytes. A single segment can have
a different window and remains a separate choice. Filtering the
menu for dominance gives exactly all nondominated cost pairs
from every legal field assignment. The generic cost record
uses header bits including the magic, zero copy rounds and
the declared window. Body and trailer are unchanged constants.
This minimizes neither actual memory allocation nor CPU time.

## Oracle and per-frame findings

`lake exe ZHeaderStudy` enumerates descriptor bytes and
compatible window fields across 240 requests, including both
checksum flags and counts beyond the representable ranges.
For fixed widths the required compatible ID and size fields
are unique. It compares against all eight form subsets.
[Checks](Data/ZHeaderChecks.txt) include 384,246 compatible
headers, 1,920 frontiers and 1,274 canonical header reads
with an untouched suffix. Of these frontiers 760 were empty,
1,046 singletons and 114 had two points.

From the [projection corpus](ZstdProjection.md) run
`.lake/build/bin/ZHeaderStudy .research-cache/corpus/*.bin`
in a C-locale shell. The [rows](Data/ZHeaders.csv) are
**individual points**. Do not combine a minimum window from
one row with the length of a different row.

* With size disclosure preserved there are 66 points over
  55 workloads. All eleven Lean block-local encodings allow
  strictly smaller windows at the same header length.
* Ten external frames offer a smaller window for one extra
  byte. At level 3 on `kennedy.xls`, (9 bytes, 1,029,744)
  and (10 bytes, 720,896) are both efficient.
* At level 1 on that file the input is (10, 524,288). A
  counted frame gives (10, 360,448). A segment gives
  (9, 1,029,744). An early rollup erroneously combined the two
  changes. The per-point check shows there is no strict joint
  improvement under preservation in this example.
* Permitting all forms gives 89 points over the same workloads.
  A six-byte grid header omitting the size is available for
  every external sample. A caller may rely on the size for
  preallocation. Dropping it needs a separate decision.

This study compares header declarations. The next step is
a semantic and wire proof for the entire reheadered series
under the appropriate validation and dictionary premises.
