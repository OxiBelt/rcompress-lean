# Inspect a compressed DEFLATE payload and both wrappers

The [sparse evaluator](ChecksumExecution.md) previously
started from an LZ parse. This adapter starts from bytes.
It computes the regenerated length, CRC-32 and Adler-32
without constructing a regenerated output. It can also
return the exact compressed field and trailing bytes for
subsequent wrapper transformations.

## Raw stream proof

`Deflate.Inspect.read` calls the existing
[bounded-refill token machine](WireReplay.md). It consumes
stored, fixed or dynamic blocks and handles final padding.
The resulting token list goes to the
[ascending checksum schedule](ChecksumOrder.md). Syntax
and the position-based LZ validator have different roles.
An otherwise complete token list can still refer to
unavailable source data or exceed the window or quota.

`read_eq` identifies the exact result with applying the
corresponding summary to `Deflate.readStream`. The proof
uses `Live.same` to expose the reference token path and
`expand_iff` to relate the ordinary output-producing
engine to independent token semantics. Neither function
must be run by the new inspector. `independent` allows
the refill width and the proved recovery schedule to vary.

`raw_eq` specializes the result to the two checksums with
preset compensation. `payload_iff` establishes that the
returned compressed field itself satisfies the stream
relation and the input is exactly that field followed by
the returned suffix. In particular unused high bits of the
final byte are preserved verbatim. `raw_file` enforces
strict end of input.

## Gzip and zlib

`member_iff` checks the gzip header including its optional
fields, preserves the exact raw payload and compares both
little-endian trailer fields. `fromMember` proves coverage
of every valid member within credit. `member_eq` also
accounts for all failures and exact suffix handling.
The reported length is a natural number. Only the
comparison with ISIZE uses modulo 2^32.

`zlib_iff` accounts for the opening, the preset flag,
the full dictionary checksum if selected, the advertised
window and the big-endian data checksum.
`seed_iff` characterizes dictionary use. Provisioning an
unused dictionary must have no effect. `fromZlib`,
`zlib_eq` and `zlib_file` establish coverage and alignment
to both the suffix reader and the strict file helper.
The wrapper readers use the existing complete DEFLATE
profile. The raw primitive is parameterized by the rule.

### Concatenating results

A gzip file can contain multiple members. Start each
member's history and checksum anew and subtract the actual
length from shared output credit. For the whole-file
summary combine adjacent summaries X and Y, preserving
their order. Let n be Y's length. Then

* the lengths add
* the combined finalized CRC is T^n(X.crc) XOR Y.crc,
  where T shifts through eight reflected zero bits
* unpack Adler into pairs (A,B) and (C,D). The result
  is (A+C−1, B+D+n(A−1)) modulo 65521.

`crc_join`, `Sums.combine` and `adds` prove the laws with
the correct initial and final constants. The CRC operation
uses the [logarithmic displacement](CRCCopy.md). Adler uses
guarded differences. `many_eq` proves the summary of any
accepted series with an arbitrary earlier accumulator.
`gzip_file` proves exactly the file decoder's success and
failure behavior, including zero members, an invalid later
member and insufficient remaining credit.

## Costs and limits

The inspector holds compressed input, token metadata, an
execution plan, tables and a bounded working checksum bank.
See [demand planning](ChecksumDemand.md) for the exact
number of scheduled states and the near-dense family.
Stored bytes turn into individual literal tokens. The
implementation can require more memory or work than
ordinary decompression on such input. It still validates
the expanded length for every admitted copy. It does not
validate before tokenization. Include compressed input and
token allocation limits for any future bounded host.

`payload` uses list lengths and a prefix copy to retain
the exact compressed field. On a long sequence of small
members, repeatedly counting suffix lengths can have
quadratic total cost. This implementation provides a
reference for a later cursor-based adapter. The result
does not establish native throughput or bounded total
streaming latency.

## Reproduction

The [external corpus comparison](Data/InspectCorpus.csv)
checks raw DEFLATE, gzip and zlib at levels 1, 6 and 9
on all 11 files, 99 inputs. GNU gzip 1.14 supplies the
gzip and raw payloads, pigz 2.8 supplies the zlib form.
Each predicted triple is checked against the original
length and the existing independent byte folds.
The series tests use the 2810784-byte chain, 66 flag
settings and 64 optional-header members regenerating
1600 bytes.

Generate the cached inputs with the
[corpus protocol](Corpus.md), the
[optional fields](HeaderScans.md), the
[zlib flag fixtures](ZlibMinimum.md) and the
[wrapper concatenation commands](StreamingWrappers.md).
Run from the repository root.

```bash
set -euo pipefail
lake build InspectStudy
.lake/build/bin/InspectStudy --archive .research-cache |grep '66 flag settings, 2810784 corpus bytes, 1600 optional-header bytes'
lake exe InspectStudy --oracle | grep '96 block/header combinations, 64 paddings, 17 members, 5 presets'
.lake/build/bin/InspectStudy .research-cache/corpus/*.bin | cmp - Research/Data/InspectCorpus.csv
```

The compact oracle takes 32 gzip flag combinations times
three block families and runs each at four refill settings.
For the empty fixed block, the ten meaningful bits leave
six free bits. All 64 variants were returned byte for byte.
The tests include 17 members with varying lengths, five
preset-backed messages, invalid trailer bits, missing
presets, insufficient quotas and trailing bytes.

## Handoff

Use a scoped view of the compressed field where possible.
Check all header and trailer semantics before returning a
validated record. Scope any dictionary lookup to its complete
binding. Preserve caller-visible trailing data at a member
boundary. Require exact consumption for a whole-file result.
An aggregate digest alone conveys neither original boundaries
nor optional metadata. Preserve the per-member records if
those observations matter.
