# How many prefix probes does one copy need?

The [CRC](CRCCopy.md) and [Adler](AdlerCopy.md) constructions
read three prefix states. Is it sufficient to read fewer, or
to choose a better pair of positions? This study gives
worst-case answers within a precise observation model.

## Observation model

The history is a 15-byte string h. A query at position i
returns the **internal checksum state** on the first i
bytes, saturated at the history length. A CRC state is
one 32-bit word before final complement. An Adler state is
the ordered pair of reduced components with initial (1,0).
A probe obtains one full state. Reading the current
checksum also counts as a probe.

The task is to compute the updated state after a valid
copy at distance 10. All histories can be produced by
literals. The 15-byte copy ends after the first five bytes
of the second traversal. The 10-byte copy ends at the
period boundary. All distances and lengths in this study
fit the DEFLATE restrictions.

In `Two`, the first probe position is an arbitrary natural
number. The first answer chooses the next position. The
output can be any function of both answers. It can ignore
one or both, permitting early return. The algorithm can
know the copy parameters and perform unlimited arithmetic.
It has no additional observation of the history. In
particular no bytes, previous transcriptions, auxiliary
per-message summaries or cached current state are free.
These are deterministic exact algorithms. The lower bound
is about information, with no timing interpretation.

## Three probes are necessary and sufficient

For each checksum, choose a base history and three variants.
Every variant changes the result of the 15-byte copy.
Divide the possible positions into three zones, 0…9,
10…14, and 15 or later. Each variant preserves all prefix
states outside its own zone.

For CRC the base is all zeros. Two variants place the bytes
01 96 30 07 77 at offsets 4 and 9 respectively, counting
from zero. The third sets the final byte to one. For Adler
start with a two at each of offsets 5 and 10, and zeros
elsewhere. Replace one of the triples 0 2 0 surrounding
these positions by 1 0 1, or set the final byte to one.
The triples agree in sum and first moment. The files
`CRCBlind`, `AdlerBlind` and `ReadProof` contain explicit
data and kernel evaluations.

Run a proposed algorithm on the base history. The two
probes touch at most two zones. Change the variant in
the untouched zone. The initial answer is unchanged, hence
the algorithm asks the same second question. That answer
is unchanged too. Consequently the output agrees, yet the
correct updated states differ. `RCompress.LZ.Cuts.lower` in
`ReadTwice.lean` formalizes the argument. `same`
extends the finite check over positions 0…15 to arbitrary
natural indices. The proof allows positions other than the
three used by the algorithm.

`needThreeCRC` and `needThreeAdler` rule out two reads.
`threeCRC` and `threeAdler` instantiate the constructive upper
bound at positions 5, 15 and 10. This establishes the
exact optimum for the stated copy over all histories.

## Two probes at the period boundary

For a 10-byte copy, the residual source end coincides with
the source start. Reading 5 and 15 suffices.
`lowerCycle` uses the first and last variants. Any single
probe misses at least one of their zones. Both variants
change the updated checksum for this length. Thus
`crcPair` and `adlerPair` rule out one read. The matching
upper bounds are `twoCRC` and `twoAdler`.

## Independent check and application

`ProbeStudy` forms the four-history decision problem for
each checksum and length. It enumerates probe positions,
partitions by observed states and recursively asks whether
each class can be solved in the remaining depth. A constant
target can return immediately. A question separating no
histories can be skipped. This independently verifies
the finite witness depths. For m histories, p possible
positions and depth k, direct recursion can grow like
(pm)^k, before grouping work. It is an oracle for small
instances only. The proof itself applies to all histories.

```bash
set -euo pipefail
lake exe ProbeStudy | cmp - Research/Data/PrefixProbes.csv
```

[Witness states](Data/PrefixProbes.csv) record CRC words or
the packed Adler pair B·65536 + A. This packing is injective
on the reduced domain. The four combinations have minima
2, 3, 2 and 3 respectively. The two CRC variants changing
the first and final zones happen to give the same updated
state for the 15-byte copy. Both differ from the base, which
is all the indistinguishability proof needs.

A streaming implementation usually has the current state
already in a register. Count that as one known observation
when transferring these bounds. Plan two additional inputs
for the 15-byte case and one for the full-period case.
Deduplicate prefix positions whenever r = 0. Do not infer
a universal three-read rule for all distances. For short
seeds, the endpoints can reveal more information about the
interior than they do in the constructed histories.
