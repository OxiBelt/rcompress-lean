# Substituting a Brotli header across complete meta-blocks

## Certificate

A [profile](../RCompress/Formats/Brotli/BrotliPatch.lean)
stores the original window declaration, the maximum over resolved
sites and the body bit count through the first header requiring
alignment, or through the final meta-block if none does.
`Certified` relates these fields to a derivation for the
original bytes with the supplied context and dictionary.
A record typed as a profile is not by itself a validity proof.

The target must be legal in the supplied mode, keep the
large-window flag unchanged and meet the [exact address
condition](BrotliAddresses.md). Then `Certified.correct`
proves the result of the indexed prefix edit is a full stream
with the original decoded bytes and the predicted wire length.
`Certified.minimal` gives the least allowed exponent.
The smallest exponent may have a longer header. No objective
is chosen implicitly here.

## Composition

1. The [meta-block trace](../RCompress/Formats/Brotli/TrackedMeta.lean)
   distinguishes coded, raw, metadata and empty endings.
   A coded payload contains the [command trace](BrotliCommandTrace.md).
   Its bits are reusable at every phase. Empty endings consume
   no payload. A raw or metadata payload starts with the zero
   fill prescribed by its new position and preserves the rest.
2. [JoinPadding](../RCompress/Core/JoinPadding.lean)
   composes the first marked position across arbitrary
   fragments. If an earlier fragment already contains a cut,
   the next fragment has the same phase and needs no repair.
   Otherwise carry the pending mark through the earlier length.
3. [TrackedSequence](../RCompress/Formats/Brotli/TrackedSequence.lean)
   lifts both effects through any finite meta-block sequence,
   including recent-distance state and dictionary sources.
   The final transport uses the [prefix lane
   theorem](FirstAlignment.md). The resulting length is the
   retained byte count plus the newly rounded prefix length.

The procedure respects the alignment and final fill of
[RFC 7932 §9](https://www.rfc-editor.org/rfc/rfc7932#section-9).
Enlarging or shrinking a declared window is conditional.
A smaller legal exponent can produce a larger byte stream,
and changing the large-window flag can change the grammar.

## Constructive family and compatibility

[PairMeta](../RCompress/Experiments/PairMeta.lean) constructs
a certified first raw block of 1 through 65,536 bytes and
a final metadata block of up to 16 MiB. All valid same-mode
window pairs preserve decoding. The first cut is after the
20-bit raw header. The observation does not depend on the
contents of the raw or metadata section.

`lake exe BMetaStudy .lake/bridge-meta` checks every
pair of ordinary exponents and every pair of extended ones
on representative bodies. All [3,034 layouts](Data/BMeta.csv)
matched new encoding of the same blocks and the Lean decoder.
Over the 225 ordinary pairs the maximum replacement prefix was
four bytes. For 2,809 extended pairs it was two. Corpus-level
compressed streams require an executable source observer.

One output per target was also passed through Lean's independent
streaming reader. For [external checking](Data/BMetaCLI.csv)
use Brotli CLI 1.2.0 on the files produced above. For example,

```bash
set -eo pipefail
dir=.lake/bridge-meta
for f in "$dir"/ordinary-*.br "$dir"/large-{10..30}.br
do
  brotli -dc < "$f" | cmp - "${f%.br}.bin"
done
```

That CLI recovered all 36 targets in this loop. It rejected
each of the other 32 extended declarations, exponents 31
through 62. [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6)
permits a smaller profile under its stated conditions. The
measurement does not identify the implementation's internal
reason for refusal. The model retains the full exponent range.
