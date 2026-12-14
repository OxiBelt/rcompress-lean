# How far can a Brotli coding header move?

## Invariance

[ModeControl](../RCompress/Formats/Brotli/ModeControl.lean)
factors the complete coding grammar at the first distance book.
Capture the category descriptions, postfix and direct settings,
literal modes, both context maps, literal trees and insert/copy
trees as one unchanged prefix. The parser also computes its
typed fields. The [list transducer](../RCompress/Formats/Brotli/BookGroup.lean)
then composes the [single-book intersection](BookPort.md) for
every distance book, with independent continuations.

[ModeTransfer](../RCompress/Formats/Brotli/ModeTransfer.lean)
proves acceptance equivalent to the source coding parser with
`FitsOrdinary`. The predicate quantifies over *all* active
distance symbols in the source state. It is automatic on a
valid ordinary header. The transducer preserves the parser
boundary and supports exact bit-level reversal.

[InstructionTransfer](../RCompress/Formats/Brotli/InstructionTransfer.lean)
proves the *grammar* for an instruction equal for both modes.
For explicit distances, successful context lookup identifies a
member of the original book list. Its active support permits
both numeric distance readers. Implicit references use symbol
zero, which is in range for every layout. The result includes
context selection, block-type transitions, literal bytes,
references, consumed bits and every failed read. It does not
allow a different history size to change the resolved source
address. That requires the [address test](BrotliAddresses.md).

## Bound and witness

Let `k` be the number of distance trees, `s` the total simple
identifier count and Δ the field price from [BookPort](BookPort.md).
The exact increase is `s × Δ`, bounded by `4k × 2 ≤ 2,048` bits.
There is no additional code-length increase in the commands.
The theorem concerns one coding header, independent of any
other meta-block or final fill.

[ControlPeak](../RCompress/Experiments/ControlPeak.lean)
realizes the bound with postfix and direct fields zero and
256 skewed books on identifiers `[16,23,0,1]`. The first
identifier has the single-bit code zero. One additional
zero bit selects distance one. The command book is a
singleton on 136 and the literal book emits zero. Reuse
the [large category construction](BrotliHeaderLimit.md)
for the distance channel, visiting all 256 types.

[ControlStream](../RCompress/Experiments/ControlStream.lean)
constructs valid streams in both modes. Each command inserts
one zero then copies two at distance one. First take 16,625
commands in type zero and switch 255 times for one command
each. The body has 34,780 bits and the output has 50,640
bytes. The ordinary exponent is 16 and the extended exponent
is 25. The header grows from 25,884 to 27,932 bits.
Including WBITS and final padding, the complete files are
7,586 and 7,844 bytes. The 258-byte difference is also the
largest possible for one such edit without internal alignment.
WBITS can grow by at most thirteen bits and
`ceil((2048+13)/8) = 258`.

## Reproduction and port boundary

Run `lake exe BSwitchStudy .lake/bswitch`. Compare
[rows](Data/BSwitch.csv) and
[SHA-256 digests](Data/BSwitch.sha256).
The study checks a four-bit continuation in both directions,
then each stream with exact credit and one byte short.
Brotli 1.2.0 decoded both generated streams to the expected
bytes with this command from the generated directory.

```sh
for file in ordinary.br extended.br
do
  brotli -dc < "$file" | cmp - expected.bin
done
```

A port can budget 256 extra bytes for a coding header alone.
Retain either the recipe or stable input spans for the
up to 256 distance books, plus the parsed decoder state.
Budget alignment, window declaration and any preceding
unchanged span separately. These measurements establish
a wire-size bound and an interoperability example. They
give no CPU speed estimate.
