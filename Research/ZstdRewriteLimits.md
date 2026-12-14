# Maximum savings from internal header normalization

**Objective.** Keep the frame header and checksum exactly
as received. Apply just the [two-field rewrite](ZstdBlockPatch.md).
For a series with N > 0 frames let U and V be the input and
rewritten lengths in bytes. Assume successful semantic
decoding under the selected rule, including any applicable
dictionaries, not merely successful framing.

| Count interpretation | Proven inequality | Upper limit on bytes removed |
|---|---|---:|
| First byte, the default | 7U + 18N ≤ 10V | 30% |
| Numeric zero, an alternative | 5U + 18N ≤ 8V | 37.5% |

The percentages are limits relative to the original *encoded*
size. They do not compare two compression algorithms applied
to a corpus. For every finite nonempty series the additive
term precludes equality with the limiting percentage.

## Proof

A compressed block still needs its three-byte block header,
at least one literal-header byte, and a count byte. Thus
V is at least five locally, and at most three bytes disappear.
This gives the second inequality on each block without the
18N term.

For the first-byte rule, a shortening of the count requires
a positive number of sequences. The shortest such section
includes at least the count, a modes byte and one reverse
stream byte with a marker. Thus a three-byte saving requires
at least seven result bytes. If the saving is at most two,
five result bytes already suffice for 7U ≤ 10V. Raw and
RLE blocks do not change.

[SequenceFloor](../RCompress/Cost/SequenceFloor.lean)
proves the field lower bounds. [NormalizationRatio](../RCompress/Cost/NormalizationRatio.lean)
sums them over accepted blocks. [SeriesRatio](../RCompress/Cost/SeriesRatio.lean)
adds the unchanged header and trailer. Each frame has at
least six unchanged bytes (skips have at least eight),
contributing at least eighteen units to the scaled inequality.
The per-frame slack accumulates across a concatenation.

## Extremal search

`lake exe ZBoundStudy` runs [two candidate families](../RCompress/Experiments/RatioInputs.lean)
at eleven sizes. Both use nonminimal literal and count
spellings. The first seeds a four-byte history, initializes
three single-symbol sequence tables and repeats them.
The second uses only blocks with a two-byte zero count.
The [table](Data/ZBound.csv) records the scaled differences
10V − 7U and 8V − 5U in the slack column.

For parameter 256 the first family produces 778 bytes,
reducing 2,593 to 1,819. The second produces no bytes,
reducing 2,062 to 1,291. The observed differences stay at
39 and 18 across all eleven sizes. This experiment motivates
a separate proof that the limiting constants cannot be
improved. It is not evidence that typical encoders leave
such redundant fields in their output.
