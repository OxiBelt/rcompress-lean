# Validate a Shared Brotli layout across packet boundaries

[PacketLayout](../RCompress/Formats/Container/PacketLayout.lean)
specializes the [packet frame sink](ContainerFrameFeed.md).
It distinguishes the compact and extended conventions at
initialization. The profile controls interpretation of flag bit
two and the treatment of padding after a footer. No single
resolution of the incompatible [main-format](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.1)
and [ordering](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12)
text is assumed.

## State carried between complete chunks

- Compact files use the [two-bit profile control](ContainerOrderMinimum.md).
  It requires exactly one resource and excludes non-data
  events after padding is removed.
- Extended files use the three-bit control plus the
  [footer observation](ContainerFooterState.md) and
  [directory state](ContainerDirectoryMerge.md). The order
  code ensures at least one resource. The footer value,
  final placement, directory and repeat claims are checked
  against the final encoded size before success.

The fold proof splits the product into three independent
components. The ordering theorem handles compact and
extended resource counts. The footer comparison uses the
distinct offsets supplied by frame parsing. The directory
comparison covers every list and any directory position.
Together they give the batch predicate at the actual size.
`inspect_eq` proves both acceptance and refusal equal to
the original inspector on the concatenated byte list.
A streaming validator returns the decision only. It need
not retain the parsed frame.

This state accounting excludes the incomplete chunk pocket,
absolute offset cursor, profile and the input and output
buffers. In extended mode the unmatched directory queue
can grow with the file. There is one update per complete
chunk, plus the weighted comparison work and initial
reversal on a directory. No result here certifies resource
references, metadata effects or checksum validity.

## Tests

[LCheckStudy](../LCheckStudy.lean) tests twelve families
in each of four profiles. An early directory, an interior
one, partial resources, duplicate footers and a repeat
without a directory are included. Every byte cut with an
empty packet, byte-at-a-time supply, every strict truncation
and every single-bit change were compared with the original
inspector. Of 48 original cases, 30 passed. Sixteen shorter
inputs and 988 bit changes were also valid layouts. Treat
the decision of the reference predicate as the oracle.
A mutation can remove trailing damage or change only
payload data. Replay [the 16,216 comparisons](Data/LCheck.csv)
with `lake exe LCheckStudy | cmp - Research/Data/LCheck.csv`.
