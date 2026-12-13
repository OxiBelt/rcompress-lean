# Streaming zlib and gzip

## Composition

The [byte scanners](HeaderScans.md) select the wrapper configuration.
The [DEFLATE packet reader](WireReplay.md) returns a provisional output
slice and either a new state, an error or the remaining input after
the compressed stream. The wrapper must validate integrity before
declaring completion. The [general processor](../RCompress/Pipeline/Processor.lean)
keeps the observable output, first error, remaining credit and suffix
independent of caller packet splits. It permits internal representations
of the same waiting state to differ.

[Prelude](../RCompress/Pipeline/Prelude.lean) handles the transition
from header to payload, including leftover bytes in the same call.
[Sealed](../RCompress/Pipeline/Sealed.lean) adds each newly released
output slice to the running checksum. It also updates on the final
slice. The [trailer comparison](../RCompress/Pipeline/Trailer.lean)
consumes only the matching prefix of the expected trailer, retaining
at most eight unmatched bytes. A mismatch is final. The
[composition theorem](../RCompress/Pipeline/SealedSpec.lean) relates
success to the opening fields, raw stream grammar, exact integrity
bytes, budget and unused suffix.

## Integrity state

[Integrity](../RCompress/Formats/Integrity.lean) uses the verified
5,552-byte Adler batches for each zlib output chunk. Between calls
both residues are below 65,521. The checksum covers the output
alone. Under FDICT the dictionary identifier is a separate Adler
value over the entire supplied preset. The advertised window is
enforced when reading DEFLATE copies. The [zlib proof](../RCompress/Formats/Zlib/ZlibStream.lean)
covers either the no-dictionary specialization or the supplied
dictionary scanner, including a bare stream with a dictionary
available. The strict helper rejects trailing data.

For gzip, accumulate the CRC-32 with the verified slicing-by-four
update and maintain the decoded count as a 32-bit vector. Modulo
addition proves ISIZE even across a wrap. Neither the compressed
bytes nor the header fields enter this CRC. FHCRC is handled
separately by the compact header scanner. [GzipStream](../RCompress/Formats/Gzip/GzipStream.lean)
equates the result to `readMember` with the precise suffix.

The retained header state uses the typed representation, independent
of optional field lengths. The [57-bit serialization](HeaderScans.md)
can be used for a suspended gzip header. It is not necessary to pack
and unpack on every byte. The [minimal zlib state](ZlibMinimum.md)
is selected separately according to whether a dictionary is supplied.
The zlib parameter object can hold a caller-provided dictionary.
Count this input and any checksum preprocessing separately from the
negotiated history. The active DEFLATE port, checksum and unmatched
trailer bounds exclude caller I/O buffers and the current output.

## Concatenated gzip members

The [member-size proof](../RCompress/Cost/MemberSize.lean) gives a
tight minimum of 20 bytes. Even an empty fixed block needs ten bits,
so its packed payload requires at least two bytes. A ten-byte base
header and eight-byte trailer attain the other lower bounds. This
sharpens the earlier 18-byte fuel bound without changing acceptance.

At the end of a member, reset the scanner, CRC, output-size counter
and history. Carry the output credit forward. A packet may end
between members or partway through one. A clean end of file is
permitted only in the former case and only after at least one member.
Use [FilePackets](../RCompress/Formats/Gzip/FilePackets.lean) for
the tail-recursive within-packet restart loop. After a partial member
finishes, at most floor(remaining input / 20) further *complete*
members fit in its suffix. [MemberFuture](../RCompress/Formats/Gzip/MemberFuture.lean)
expresses what any possible future input can complete.
[GzipFile](../RCompress/Formats/Gzip/GzipFile.lean) uses that relation
to prove exact equality to the independent file grammar on every
finite list of packets. Empty packets do not imply EOF.

[TakePrefix](../RCompress/Cost/TakePrefix.lean) removes unread bytes
from the DEFLATE expansion charge. [EnvelopeSpace](../RCompress/Cost/EnvelopeSpace.lean)
lifts the bound across opening and trailer stages. Each successful
gzip packet preserves the credit equation and emits at most 1,032
times the number of input bytes, even when it contains several
member endings. This also bounds successful zlib and single-member
gzip packets. The model prices neither temporary copies during list
concatenation nor the caller's IO arrays as retained history.

## Driver and failure policy

[Pipe](../Pipe.lean) accepts the following command forms.

```text
Pipe zlib INPUT_BYTES OUTPUT_LIMIT [PRESET_PATH]
Pipe gzip-member INPUT_BYTES OUTPUT_LIMIT
Pipe gzip INPUT_BYTES OUTPUT_LIMIT
```

Use positive input chunk sizes. The member command is strict about
trailing input, while the file command expects a nonempty series of
complete members. The lower-level member API returns unread bytes
instead. The driver reports definite DEFLATE syntax, history and
credit failures with exits 2, 3 and 4. An incomplete or undecided
prefix at EOF yields 5. Trailing data in a strict single-stream
command yields 6. Opening failure including a missing or mismatched
preset yields 7. Trailer failure yields 8. Command errors use 1.

The driver flushes provisional output. It may already have returned
bytes when a later field, checksum or member fails. A consumer
requiring transactional semantics must stage those bytes or roll
them back. The whole-input and list-of-chunks helpers discard partial
results on failure. Their complete returned lists are not part of
the streaming-space claim. In a future implementation, preserve the
distinction between awaiting a trailer and completion between members.

## Reproduction

Use the [corpus](Corpus.md), [flag vectors](ZlibMinimum.md) and
[optional-header vectors](HeaderScans.md). The following commands
run from the repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
cd .research-cache/corpus
p=../../.lake/build/bin/Pipe
for f in *.bin; do
  for level in 1 6 9; do
    pigz -z -n -p 1 -"$level" -c < "$f" > "$f.$level.zz"
    for cap in 257 4096; do
      "$p" gzip-member "$cap" 1100000 < "$f.$level.gz" | cmp - "$f"
      "$p" zlib "$cap" 1100000 < "$f.$level.zz" | cmp - "$f"
    done
  done
done
cat *.bin.6.gz > chain.gz
cat *.bin > all.can
for cap in 23 4096 1048576; do
  "$p" gzip "$cap" 2810784 < chain.gz | cmp - all.can
done
cd ../flags
for f in *.zz; do
  "$p" zlib 1 13 preset.bin < "$f" | cmp - message.bin
done
cd ../optional
for f in *.gz; do
  "$p" gzip-member 17 25 < "$f" | cmp - input
done
for i in {0..31}; do cat "$i.short.gz" "$i.large.gz"; done > packed.members
for i in {0..63}; do cat input; done > answer
for cap in 257 65536; do
  "$p" gzip "$cap" 1600 < packed.members | cmp - answer
done
```

All 132 corpus comparisons, 66 preset-configuration vectors, 64
optional-field vectors and five concatenation checks passed.
Both external tools also recovered the complete Canterbury chain.
Removing its last unit of output credit produced exit 4. Removing
the final byte of the 64-member chain produced exit 5. A second
member caused exit 6 in the strict member command. Wrong integrity
bytes caused exit 8. The [integrity tests](../Checks/Integrity.lean)
exercise 2,813 wrapper partitions, dictionary handling, trailer
splits and a synthetic size wrap. The [file tests](../Checks/Members.lean)
cover member boundaries, empty members, history reset and late
failures. These experiments compare bytes and state, with no claim
about native CPU performance.
