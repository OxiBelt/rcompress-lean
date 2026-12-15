# Structured extra fields and checked metadata writes

[RFC 1952 section 2.3.1.1](https://www.rfc-editor.org/rfc/rfc1952.html#section-2.3.1.1)
defines a sequence inside an advertised extra region.
[GExtraModel](../RCompress/Formats/Gzip/GExtraModel.lean) models each identifier, two-byte little-endian
payload length and payload, excluding the reserved
zero second identifier. The independent sequence
relation requires exact exhaustion of the region.
The parser is sound, complete and unambiguous.

## Separate contracts

Skipping XLEN bytes preserves the subsequent header
cursor without interpreting the contents. It cannot
establish the structured relation. For example,
03 00 41 70 00 00 leaves one unread byte when the
first three region bytes are taken opaquely. They
cannot contain a complete record. Changing XLEN to
four gives one empty subfield. A structured consumer
must not borrow bytes from a later header field.

For r records and d payload bytes the region length
is 4r+d. Exactly the empty pair or positive r with
4r+d < 65,536 is feasible. The maximum record count
is 16,383, still leaving three payload bytes. One
record can contain 65,531 payload bytes. Even on
malformed regions the scanner attempts at most
16,384 subfields, and this bound is attained. This
counts record attempts, with byte copying separate.

## Member writer

[ExtraWriter](../RCompress/Formats/Gzip/ExtraWriter.lean) checks metadata before emission. On success
it preserves the structured fields, message and tail
under sufficient output credit. It also projects to
the ordinary reader. Total size adds the header and
eight trailer bytes to the shortest of the specified
trained dynamic, fixed and stored encodings.
Record order and repeated identifiers survive. No
semantics specific to an application identifier is
assumed. Keep the opaque path for callers that only
need to skip the region.

[GExtraStudy](../GExtraStudy.lean) enumerates possible subfield cuts independently
over all 88,573 ternary words through length ten.
Exactly 1,303 parse. [GRecordStudy](../GRecordStudy.lean) covers all 32 low flag
patterns, including empty, repeated and maximum-size
layouts. It tests refusal of invalid metadata and
distinguishes the structured and opaque paths.

```bash
set -eo pipefail
lake exe GExtraStudy | cmp - Research/Data/GExtra.csv
lake exe GRecordStudy .lake/grecord | cmp - Research/Data/GRecord.csv
for file in .lake/grecord/*.gz; do
  gzip -dc "$file" | cmp - "${file%.gz}.bin"
  pigz -dc "$file" | cmp - "${file%.gz}.bin"
done
```
