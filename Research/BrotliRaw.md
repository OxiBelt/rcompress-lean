# Cut stored and metadata payloads at every delivery

The [rolling decoder](BrotliRolling.md) bounds retained history, but
a partial stored block can be unpacked into bits at every input call
and delivered only after its final byte arrives. Metadata can force
the same work even though it adds no output. This study changes the
checkpoint after the header, before either whole-payload transition.
Its exactness criterion is the result for **every future input**.
The byte release schedule is deliberately different.

## Characterization

A byte-aligned delivery may stop partway through a raw production.
Exactly suffixLength mod 8 leading bits must be padding. The
remaining bits encode whole octets. [AlignedData](../RCompress/Spec/AlignedData.lean)
proves this decomposition and the precise success and failure
conditions of the original aligned-literal reader. A nonzero
padding bit permanently precludes success.

Suppose m bytes of an n-byte payload have arrived with correct
padding. At a settled checkpoint under sufficient credit, m < n.
Otherwise the old transition would already have succeeded.
For raw data append the m bytes to history. For metadata discard
them. In both cases clear all buffered bits, reduce the remaining
count to n−m and resume at a byte boundary. For every later byte
sequence the observations are equal.

* If fewer than n−m bytes follow, both decoders remain incomplete.
* Otherwise the resulting history, last flag and remaining wire
  bytes agree exactly. Both can use the same suffix parser.
* The demand for a raw production is prior size plus remaining
  length. It is invariant under the change. Metadata never reserves
  output.

[RawTail](../RCompress/Spec/RawTail.lean) and
[RawReady](../RCompress/Spec/RawReady.lean) establish these claims
on the earlier transition system. [RawCheckpoint](../RCompress/Pipeline/RawCheckpoint.lean)
constructs the rolling state and accounts for early rejection.
[RawStream](../RCompress/Pipeline/RawStream.lean) carries equality
of future results through any number of deliveries and drains.

## Executable shortcut

When a call starts at a verified byte boundary inside the payload,
no bit-level parse is needed for that portion. If the new bytes fit
strictly inside the remaining range, update history or skip directly.
If the new bytes reach the end, consume exactly the remainder and
resume on the tail. Keep the usual bit parser for a call that starts
before the checkpoint. [RawInterior](../RCompress/Pipeline/RawInterior.lean)
and [RawBypass](../RCompress/Pipeline/RawBypass.lean) prove exact
checkpoint equality with the simpler transformation. [RawSpace](../RCompress/Cost/RawSpace.lean)
proves that any successful return in one of the two payload stages
has zero unread bits. It also gives the output, remaining count and
credit bounds on an interior chunk and proves the complete driver
equivalent to ordinary and Shared Brotli decoding.

Choose the new path with `Pipe br INPUT_BYTES OUTPUT_LIMIT eager`
or `Pipe br-shared INPUT_BYTES OUTPUT_LIMIT eager [raw|serialized PATH]`.
The prior checkpoint mode remains available with the same arguments
without `eager`. Buffer or roll back provisional bytes if an application
cannot expose data before successful EOF.

The memory result is local to these two payload types. Pending
headers, compressed commands, trailing bytes and failures that
cannot yet be distinguished from incomplete productions need
separate treatment. Command output bursts are also unaffected.

## Repeated work and latency

Start after the fill bits with n complete payload bytes to come.
On one-byte deliveries the old parser sees exactly 8i already
buffered bits at the start of call i+1, for i from zero through n−1.
[RawExposure](../RCompress/Cost/RawExposure.lean) proves their sum
is 4n(n−1). This counts repeated exposure to the parser and
rebuilding the list tail in the existing checkpoint scheme. It is
not a count of CPU cycles. After the new cut, previously consumed
payload bytes cannot contribute to that sum. The first call may
still have to unpack bits and check fill.

[Raw.csv](Data/Raw.csv) compares the two schedules for stored
blocks and paired metadata, with the same data and all nonpayload
fields included in each measurement. Minimize input calls, bytes to
first committed output, largest pending output, maximum unread bit
count, sum of reoffered bit counts, and number of nonempty output
writes, separately for each kind and n. 80 of 100 points are
nondominated including ties.

| Case, one-byte deliveries | First output by input byte | Peak output | Maximum unread bits | Reoffered bits | Writes |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2,048 stored bytes, baseline | 2,051 | 2,048 | 16,379 | 16,775,190 | 1 |
| Same, eager | 4 | 1 | 15 | 22 | 2,048 |
| Two 2,048-byte metadata fields, baseline | 8 | 120 | 16,382 | 33,554,761 | 2 |
| Same, eager | 5 | 120 | 44 | 261 | 5 |

At 512 bytes per input, the stored example released up to 512
bytes in five writes, bypassed bit conversion for 1,539 payload
bytes and reoffered no bits. The tradeoff between output calls and
first-byte release is real. A caller may independently coalesce
output to its own threshold. No native speedup is inferred.

## Metadata and adversarial cases

[Metadata](../RCompress/Formats/Brotli/Metadata.lean) supports
both last flags and the four canonical MSKIPBYTES settings from
[RFC 7932 §9.2](https://www.rfc-editor.org/rfc/rfc7932.html#section-9.2).
Length zero uses no extra bytes. Otherwise encode n−1 in its
shortest positive byte width. Include all mandatory zero fill.
[MetadataEcho](../RCompress/Formats/Brotli/MetadataEcho.lean)
constructs a raw block, metadata, a nonfinal copy from pre-metadata
history, then final metadata. It proves the reconstructed output
for all ordinary windows meeting the stated lengths. Metadata is
absent from output and leaves copy state intact.

[RawStudy](../RawStudy.lean) checks empty data, corruption at every
bit of six small streams, truncations, trailing bytes, partitions
and three credits. Of 9,567 cases, 1,663 decoded and 296 detected
bad alignment early. Another 3,417 had provisional output at
eventual failure. All final results agreed with the independent
decoder. Both the Lean driver and Brotli CLI 1.2.0 recovered all
18 paired metadata fixtures with lengths 0, 1, 2, 255, 256, 257,
65,535, 65,536 and 65,537 at each location. The earlier 3,930
partition cases also passed with the eager schedule.

## Replay

```bash
set -euo pipefail
lake build Pipe RawStudy
r=.lake/build/bin/RawStudy
p=.lake/build/bin/Pipe
$r --oracle
$r --study | cmp - Research/Data/Raw.csv
$r --vectors .lake/meta-cuts
for f in .lake/meta-cuts/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
  $p br 7 124 eager < "$f" | cmp - "${f%.br}.bin"
done
```

The [rolling corpus replay](BrotliRolling.md#replay) also passed
with `eager` immediately after each output limit on 44 complete
streams, 44 reference prefixes, 11 raw-dictionary prefixes and
18 crossing or control fixtures.
