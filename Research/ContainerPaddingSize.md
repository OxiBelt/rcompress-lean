# Every gap in shortest-field padding sizes

[RFC 9841 §8.4.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.1)
directs writers to use a longer padding chunk for a
larger gap. Its physical size includes its own
length field. The [existing exact-size writer](../RCompress/Algorithms/ExactPadding.lean)
selects the smallest feasible width and proves the
first exceptional span at 129 bytes. [PaddingSize](../RCompress/Formats/Container/PaddingSize.lean) solves
the full inverse problem.

## All eight exceptions

For payload length x let w(x) be the length of
its shortest varint. The function x+w(x) increases
strictly and skips one integer at each radix
boundary. For 1 ≤ j ≤ 8, a span of 128^j+j cannot
equal x+w(x). If x is smaller than 128^j then
w(x) ≤ j. Otherwise w(x) > j.

Conversely take the minimal feasible field length k
at positive t ≤ 2^63+8. If x=t−k could use a shorter
field, x < 128^(k−1). Minimality also forces
x+1 ≥ 128^(k−1). Thus x is exactly 128^(k−1)−1.
This proves necessity. At each such exception
k = j+1 and w(x) = j. At every other span
`direct` proves byte equality with the ordinary
shortest writer, using uniqueness at a fixed digit
count.

The one-chunk solution at a gap uses a redundant
high zero digit under the [§4 grammar](https://www.rfc-editor.org/rfc/rfc9841.html#section-4).
A shortest-only consumer cannot support that exact
single-chunk span. Preserve the policy distinction.
The existing width rule starts at the shortest width
of t−1 and needs at most one decrement. Actual
payload emission still writes the required zero bytes.

## Checks

[PWidthStudy](../PWidthStudy.lean) enumerates all nine possible field sizes
for 66 boundary spans, including the maximum total.
All length fields round-trip before a fixed suffix.
The 20 small cases also materialize and parse the
whole padding chunk. Large cases manipulate integer
sizes and fields only. The complete exceptional
list is visible in the rows with zero compact
solutions. Replay [PWidth](Data/PWidth.csv) with `lake exe PWidthStudy | cmp - Research/Data/PWidth.csv`.
