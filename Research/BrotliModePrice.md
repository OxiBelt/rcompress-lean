# Two exact ways to price a phase-changing wire

## Goal

Given a [reusable program](BrotliModeStream.md), price every
window before emitting any candidate. Direct replay needs to
carry an incoming phase through each row. With eight possible
phases, one could store eight output lengths. Instead, consider
the function from an *absolute* incoming bit position to the
outgoing position.

## Reusable fragments

Write `U(x) = 8 ceil(x/8)`. [PhaseMap](../RCompress/Core/PhaseMap.lean)
proves closure of two forms under ordered composition.

| Form | Value at position p |
| --- | --- |
| Linear n | p + n |
| Cut r z, 0 ≤ r < 8 | U(p+r) + z |

One span of length a, then required alignment, then z more
bits, gives `Cut (a mod 8) (8 floor(a/8)+z)`. A preceding
linear span shifts the residue, a following linear span
adds to z. Composing two cuts preserves the first residue
and rounds the intervening length with the second residue.
All equalities hold at arbitrary positions. These two forms
are unique given observations on just the eight incoming phases.

If the end at position zero is at most N bits, the exact
number of reusable fragment effects is

```text
2(N+1) + 7 max(0,N−7)
```

Linear and zero-residue each contribute N+1. The other
seven residues cost eight bits before any suffix.
[PhaseClasses](../RCompress/Cost/PhaseClasses.lean)
proves a dense numbering, mutual inverse and lower bound on
any representation supporting all eight phase queries. The
universe is arbitrary bit spans and forced byte alignments.
It need not be attained by every restricted format.

## Closing a suffix

When only the final *byte count* is queried, one natural k
suffices. Its answer at p is `ceil((p+k)/8)`. Traverse rows
backwards, starting at zero. Prepending a linear span adds n.
Prepending a cut replaces k by `r + U(z+k)`. The closed key
is unique. Querying at the padding of the smaller key always
distinguishes a larger one. The key cannot in general represent
a fragment to be followed by arbitrary bits. Zero-length
forwarding and immediate alignment have the same closed key
zero, but appending one bit distinguishes them.
[PhaseTerminal](../RCompress/Core/PhaseTerminal.lean)
proves these properties.

[PhaseLanes](../RCompress/Algorithms/PhaseLanes.lean)
reduces adjacent pairs of the richer effects in independent
lanes, carrying an odd last entry unchanged. For n positive
inputs this requires n−1 combinations and exactly
`ceil(log₂ n)` levels. Every binary combination tree
covering n inputs needs at least this depth. The result
equals the serial fold. A packed array port could reuse
two level buffers of at most n entries each. The Lean proof
counts operations, without pricing contention or setup.

## Brotli instantiation

[ModePrice](../RCompress/Formats/Brotli/ModePrice.lean)
counts retained header and command spans, identifier widths,
raw and metadata bytes and all intermediate padding.
It proves both reductions equal to serialized length.
One pass per mode suffices, followed by one addition and
a rounded division per candidate. This concerns row
summaries. Traversing list lengths and building inputs
are additional work in Lean.

For a fixed valid program with c coded meta-blocks, let O
be its ordinary serialized byte size and L its large-mode
size for any admissible exponents.

```text
O ≤ L ≤ O + 2 + 256 c
```

[ModeGrowth](../RCompress/Cost/ModeGrowth.lean)
propagates an upper difference that is a whole number
of bytes. Rounding two offsets to the next byte preserves
their order and cannot increase that integral byte bound.
WBITS grows by at most thirteen bits and each compressed
coding header grows by at most 2,048 bits. There is no
extra charge per aligned row. These are comparisons of
rendering costs. Semantic transfer still requires the
address test and the source-side alphabet checks.

[GrowthFamily](../RCompress/Experiments/GrowthFamily.lean)
attains the upper bound for every c. Repeat the
[256-book witness](BrotliControlBridge.md) as a nonfinal
block c times and close with an empty final metadata block.
The closing tag has seven bits. The ordinary suffix key
is `60684c+7`, the extended key `62732c+7`.
Using exponent 16 on both sides realizes the exact byte
difference for both parities, including c=0. At the other
extreme, an empty ending after exponent 10 fits in two
bytes in either grammar. Both examples have successful
conversion theorems.

## Experiments

- `lake exe BPriceStudy` compares all linear fragments and
  all two-run, one-alignment fragments of zero-phase cost
  at most N, for each N through 128. The [independent
  simulation](Data/BPrice.csv) deduplicates eight-position
  answer lists. There are 345,858 probes across these caps.
  At N=128 there are 1,105 reusable effects but just 129
  distinct terminal queries over all phases.
- `lake exe BPriceStudy .lake/bprice` reproduces
  [six sharp pairs](Data/BPriceSharp.csv). The harness compares
  serial, parallel and emitted lengths, then tests both
  converter directions and output bytes. Brotli 1.2.0
  independently decoded all twelve files. Reproduce in Bash
  with `set -eo pipefail` and the following loop.

```bash
for f in .lake/bprice/*.br
do
  brotli -dc < "$f" | cmp - "${f%-*}.bin"
done
```
