# Minimal sequence counts and the meaning of zero

## Two profiles

[RFC 8878 §3.1.1.3.2.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.3.2.1)
branches on a zero *first byte*, then gives arithmetic
that can produce zero from two bytes. The interpretation
of that second case affects whether a modes byte follows
and whether sequence tables change. In the
[recorded registry](Data/Errata.tsv), [report 9267](https://www.rfc-editor.org/errata/eid9267)
is held for document update. It is outside the verified
correction set.

[CountProfile](../RCompress/Formats/Zstd/CountProfile.lean)
introduces an explicit choice.

- `firstByte` is the existing [sequence reader](SequenceWire.md).
  It rejects the two-byte zero. The proof `Count.strict`
  holds for arbitrary input and suffix.
- `numeric` also permits 80 00 hex to signal zero.
  At section level it consumes **exactly** these two
  bytes and preserves the incoming sequence tables.
  A further byte in the section fails. This is an
  alternative reading for interoperability tests.

The ordinary decoder and writer are unchanged. Do not
silently try another policy after rejection.

## Rewrite

[SequenceCountSize](../RCompress/Cost/SequenceCountSize.lean)
classifies all spellings of every count. The representable
numbers are 0 through 98,047. The unique shortest encoding
uses one byte below 128, two below 32,512 and three
thereafter. The only extra spelling is 80 followed by
a byte below 128, subject to the zero policy.

[CountNormalize](../RCompress/Formats/Zstd/CountNormalize.lean)
inspects at most two leading bytes. Drop the initial 80
only in the extra spelling. Reuse the old tail. A truncated
field stays truncated. Reading the result with the original
count reader agrees exactly with reading the input under
the selected policy. [SectionNormalize](../RCompress/Formats/Zstd/SectionNormalize.lean)
proves full sequence-section equivalence for every previous
table state, including failure, and minimality against every
alternative count with the same following bytes. The operation
does not touch the modes, entropy descriptions, encoded states
or extra bits. In a frame, shortening must also decrease the
enclosing compressed block size. Editing a byte pair at an
unverified position is unsound.

## Evidence

Run `lake exe ZAmountStudy` for the [radix oracle](Data/ZAmounts.txt).
It checks the empty input, all one- and two-byte strings,
all three-byte forms with a fixed two-byte suffix and every
canonical count with a three-byte suffix. All 229,377 trials
preserved the parsed value and unread tail under each policy.
Among exactly two-byte probes 127 cases shortened under
the default and 128 under the alternative.

`lake exe ZAmountStudy .lake/zamount` emits paired frames
for counts 0, 1, 2, 3, 4, 63, 126 and 127. Each regenerates
one literal followed by three more bytes per sequence.
[Lean results](Data/ZAmountPairs.csv) distinguish the two
readings. The [external check](Data/ZAmountCLI.csv) with
Zstandard CLI 1.5.7 recovered all 16 expected payloads.
For zero, the single-block frames have 12 and 13 bytes.
The result shows compatibility of these particular vectors,
without deciding which interpretation is normative.

```bash
set -eo pipefail
lake exe ZAmountStudy .lake/zamount | cmp - Research/Data/ZAmountPairs.csv
export LC_ALL=C
{
  echo "file,result"
  for f in .lake/zamount/*.zst
  do
    if zstd -qdc < "$f" > .lake/zamount/recovered 2> .lake/zamount/log
    then
      cmp .lake/zamount/recovered "${f%-*}.bin"
      echo "${f##*/},equal"
    else
      test ! -s .lake/zamount/recovered
      echo "${f##*/},rejected"
    fi
  done
} | cmp - Research/Data/ZAmountCLI.csv
```
