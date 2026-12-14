# Variable widths inside the count table

A single 36-bit or 32-bit field for every reachable cell wastes
space in the deeper levels. Take the [directly built
table](ZstdBuildCounts.md). For each band choose the least width
whose unsigned range contains every stored value, allowing zero
bits for zero. Pack at that stride, low bits first, and round
each band to a byte independently. The width can be zero for an
empty band. A budget step still moves a constant number of bits
within a band.

[Wire.Narrow](../RCompress/Core/NarrowValues.lean) establishes
the field minimum and round trip. [IndexBits](../RCompress/Core/IndexBits.lean)
uses the byte interval beginning at `floor(k/8)` and covering
`(k mod 8)+w` bits at bit address k with field width w.
That interval suffices without reading past the end. At most
six bytes cover any field of width at most 36, including unaligned
offsets. Shift right by the low three bits of k and mask to w.
The Lean model extracts into an array then evaluates the low
bits. It does not establish a particular machine load sequence.

[NarrowPrice](../RCompress/Prefix/NarrowPrice.lean) supplies
the same pricing interface on the entire proven query domain.
[NarrowBill](../RCompress/Cost/NarrowBill.lean) proves byte
minimality for a uniform stride within each band, and the
break-even formulas with three directory bytes per band.
The model includes a 16-bit starting byte offset and an
eight-bit width. The lower budget position is implicit from
level, population and family. Each of the two payloads fits
the assumed offset range. The executable uses nested arrays
of segments, so directory bytes are an abstract cost here.

## Results

`lake exe ZNarrowStudy` checks every stored field against
the original table and 1,008 complete keys per family.
The [measurements](Data/ZNarrow.csv) include byte rounding
within bands. The comparison assumes one five-byte key for
the full family or one four-byte key for direct weights,
versus seven bytes per independent-field signature.

| Metric | Full | Direct |
| --- | ---: | ---: |
| Stored fields | 25,615 | 9,870 |
| Sum of bit widths | 446,382 | 158,333 |
| Rounded band bytes | 55,928 | 19,887 |
| Including 374 directory entries | 57,050 | 21,009 |
| Break-even keys | 28,525 | 7,003 |
| Largest observed width | 35 | 31 |
| Largest byte interval | 5 | 5 |
| Sum of interval lengths over all cells | 74,345 | 27,331 |

The reduction in resident payload introduces a stride lookup,
unaligned extraction and extra packing work. The interval-length
sum counts isolated byte requests, without pricing cache reuse or
fetch granularity. A fixed-width layout still has simpler addressing.
The independent seven-byte signature has no shared count table
and avoids enumerative decoding entirely. The packed option
only makes sense when a consumer actually retains a large number
of decision signatures. The [book reuse study](ZstdWidth.md)
did not identify that workload inside the corpus frames.
