# A reversible Brotli mode and window conversion

## Contract

Fix context tables, LZ prefix, static dictionaries and their
selection policy. The two Boolean arguments of `Bridge.convert`
control whether each side permits the extended window *syntax*.
Changing a dictionary is outside this theorem. In particular,
emitting an ordinary WBITS field does not magically remove a
shared dictionary dependency. The external tests below use
the ordinary [RFC 7932](https://www.rfc-editor.org/rfc/rfc7932)
dictionary on both sides.

1. [ReadProgram](../RCompress/Formats/Brotli/ReadProgram.lean)
   captures the [phase-independent rows](BrotliModeRows.md).
   It needs at most one unit of recursion fuel per remaining
   bit. Every accepted row consumes at least one header bit.
   Retain the maximum address requirement over all coded rows.
2. [ModeStream](../RCompress/Formats/Brotli/ModeStream.lean)
   checks the opening window, total output credit, final
   meta-block and complete zero fill, including its exact length.
   The parser recovers an image precisely when the derivation
   renders the original bytes and meets credit.
3. [ModeProfile](../RCompress/Formats/Brotli/ModeProfile.lean)
   equates the domain with an independently constrained source
   stream relation. For ordinary syntax, mapping a successful
   image to its output is extensionally equal to the complete
   decoder on **all** inputs. For extended syntax the extra
   restriction is that [all active distance symbols fit the
   ordinary alphabet](BookPort.md).
4. [ChangeMode](../RCompress/Formats/Brotli/ChangeMode.lean)
   proves `convert_inverse`. Both byte decoders produce identical
   output. Parsing the destination recovers the same program,
   demand and history, with the new declaration. Conversion back
   to the original window restores the original **compressed**
   bytes, including nonminimal field order and alignment.

Every valid ordinary stream can be promoted at the same
exponent under [RFC 9841 §§6–7](https://www.rfc-editor.org/rfc/rfc9841#section-6).
For a change of exponent, if the original declared size is
below the demand then the exponent must stay fixed. Otherwise
the target size must meet demand. This is the exact condition
for preserving the resolved [source addresses](BrotliAddresses.md).
A new parse, assignment of codewords or a coincidental equality
of source bytes might permit other conversions.

## Pipeline handoff

The executable retains a reusable image with full decoded history.
The program can price or emit many targets. Borrow immutable bit
spans for controls, complex books and commands in an indexed
implementation. Use separate source and destination cursors and
reset the destination alignment at each raw or metadata payload.
An implementation that releases the captured input before final
eligibility is known needs a second pass or revocable output.
A further hypothesis is that after each block the edit recipes
and command ranges suffice to retire the parsed codebooks.
That lifetime policy has not been verified here.
There is no entropy search or match finding in the converter,
but it executes the source commands, resolves static transforms
and reconstructs history. The list implementation may repeatedly
walk suffixes to recover consumed lengths.

## Vectors and independent checks

Run `lake exe BJointStudy .lake/bjoint` to reproduce the
[eleven constructed streams](Data/BJoint.csv). The harness
tests both directions, disallowed syntax, under-budget calls
for nonempty outputs and every proper byte prefix for inputs
shorter than 400 bytes. It includes both directions of the
[sharp 256-book case](BrotliControlBridge.md). The packet
driver also checks the emitted streams in eleven-byte chunks.

Prepare [the corpus](Corpus.md) and ordinary quality 0, 4, 6
and 11 streams, then generate the extra Brotli 1.2.0 inputs.

```bash
set -eo pipefail
export LC_ALL=C
mkdir -p .research-cache/bjoint-in
for f in .research-cache/corpus/*.bin
do
  name=${f##*/}
  brotli -q 6 --large_window=25 -c < "$f" > ".research-cache/bjoint-in/$name.25.br"
  brotli -q 11 --large_window=30 -c < "$f" > ".research-cache/bjoint-in/$name.30.br"
done
(cd .research-cache/bjoint-in && sha256sum -c ../../Research/Data/BJointInputs.sha256)
.lake/build/bin/BJointStudy .lake/bjoint-corpus .research-cache/corpus/*.bin
for f in .lake/{bjoint,bjoint-corpus}/*.br
do
  brotli -dc < "$f" | cmp - "${f%.br}.bin"
done
for f in .research-cache/corpus/*.bin
do
  cmp "$f.6.br" ".lake/bjoint-corpus/${f##*/}.25.br"
  cmp "$f.11.br" ".lake/bjoint-corpus/${f##*/}.30.br"
done
```

[The 66 rows](Data/BJointCorpus.csv) compare original and
rewritten decoding, address demand and reverse serialization.

| Direction | Files | Before bytes | After bytes | Distance books | Simple identifiers |
| --- | ---: | ---: | ---: | ---: | ---: |
| 24 to extended 25 | 44 | 2,536,880 | 2,536,935 | 160 | 1 |
| Extended 25 or 30 to 24 | 22 | 1,046,048 | 1,046,020 | 92 | 1 |

Only one file per direction required any simple-book width
change. Most growth came from the new window header and fill.
All 77 targets decoded externally. All 22 downgrades also
matched the original ordinary-encoder output at the corresponding
quality byte for byte. This last agreement depends on the
fixtures and encoder choices. Inverting the conversion itself
holds by theorem for every admitted input.
