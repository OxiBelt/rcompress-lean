# Handoff · Portable shared-prefix repetition

The [crossing experiment](SharedDictionary.md#reproduction-and-interoperability)
identified a limit on interoperability with Brotli CLI 1.2.0. This
study derives a separate spelling using only references wholly inside
one source. The reader still accepts the continuation specified in
[RFC 9841 §3.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.2).
The word “portable” below denotes this strategy and the tested decoder.
It gives no guarantee about arbitrary codec versions.

## Contract

Let D be the external prefix, d a positive distance at most the smaller
of its length and 16,777,200, and n a requested length from 2 through
16,777,216. With zero-based indexing, the target is

```text
out[i] = D[|D| − d + (i mod d)]          for 0 ≤ i < n.
```

`Shared.roundtrip` proves this after serializing and reading any valid
dictionary. `Shared.size` proves a wire bound of 22 bytes and
non-regression against two earlier split encoders. Dictionary size is
excluded. These are encoders of **known** repeated suffixes. Require a
separate match proof or byte comparison to select one for arbitrary
input. A dictionary is part of the input to decompression.

## Decision tree

1. If d = 1, use the [uniform writer](BrotliTiles.md) for the last
   dictionary byte. This also covers the smallest crossing witness.
2. If n ≤ d, use one explicit reference into the dictionary, ending
   no later than its last byte. This case has no boundary ambiguity.
3. Otherwise encode d bytes from the dictionary and set r = n−d. The
   history is now exactly the d-byte suffix. Its next regular copy
   starts at byte zero. A 16-bit window holds d through 65,520. Select
   24 bits above that threshold. The window excludes the final 16
   positions of each power of two, which explains the cap on d.
4. If r = 1 the remainder cannot be a copy. The baseline appends one
   raw byte. `Shared.Padded.emit` instead puts a final insertion in
   the same block using a singleton literal book. There is no distance
   for this instruction. The byte is D[|D|−d]. This saves at least one
   wire byte by `Padded.improvement`. The general `Padded.spec` covers
   arbitrary nonempty identical-byte padding after a suffix.
5. For r ≥ 2, choose a two-command spelling by the bit prices below.
   The second regular reference may overlap its own output. It never
   reaches into the external dictionary.

`Split.Step` ties the source to the update, bounds and exact byte count.
`init`, `follow` and `grown` prove the two transitions and their
periodic result. `Split.encode` is the baseline. It shares one
command book if the combined command tags are equal, even when the
corresponding lengths differ. Otherwise it uses two meta-blocks.
`Fused.portable` fuses both copies for all r ≥ 2 and retains the raw
one-byte tail case. `Shared.encode` adds the last-insertion refinement.

## Two-symbol inversion and repricing

For two distinct symbols, transmit a simple two-symbol code. The lower
symbol is assigned 0, the higher 1, regardless of transmission order.
`Brotli.Binary` proves this by counting the ones in the width vector,
checking Kraft equality and deriving both canonical ranks. The writer
needs one comparison and no alphabet-sized table. Equal symbols use
a singleton instead. `Brotli.Duo` proves both grammars and the
incremental cost of the complete two-use book. Introducing a second
symbol in an alphabet of width w costs w additional header bits and
two payload bits.

Both instructions insert zero bytes. Use no direct distances and no
postfix bits. Denote the first tag by a, the second explicit command
tag by b, and the normal distance tail width by W. Let C = 0 if a = b
and 12 otherwise. C accounts for the second 10-bit command symbol and
its two uses. The corresponding second distance symbol costs 8.
The common costs are the window bits, 69 + 4e control and header bits,
both copy length tails and the first W distance bits.

| Second distance spelling | Additional bits | Preconditions |
|---|---:|---|
| Same full tag and tail | C + W | Always |
| Explicit cache tag zero | C + 8 | Always |
| Implicit last distance | 12 | Second copy length code below 16 |

The first full tag always pushes d. The implicit command has a different
tag from the explicit first one. Its distance book remains singleton.
The eligibility cutoff is r = 69, including that value. The price
of implicit reuse does not depend on W.

Select implicit reuse on a command tag change if eligible. Otherwise
choose explicit cache zero exactly for W > 8. An equal command tag
lets an explicit form cost at most 8, so changing it for implicit
reuse loses. At d = 2, r = 2, always transmitting cache zero would
add seven bits. At d = 2,048 and r = 2,048 the cache spelling saves
two bits. Compare rounded sizes separately.

`Fused.exact_size` proves the expression above against serialized
bits. `minimum`, `bit_optimal` and `byte_optimal` prove optimality
within the three choices. They leave other encodings open, including
first-command short distance aliases, different distance parameters,
modified split points and alternative codebooks. The selection uses a
bounded number of band, width and tag calculations. All versions must
write n output bytes. Count any prefix match search, dictionary
distribution, setup and fallback separately.

Each separate block spends 69 + 4e bits before the command and distance
tails. Combining block lengths can need at most one extra nibble beyond
the sum of the two individual extra-nibble counts. Even charging 12
additional command bits, fusion saves at least 69−4−12 = 53 bits,
hence at least six padded bytes against two separate blocks.
`gain_apart` and `gain_bytes` prove these inequalities. `pair_le` also
compares with the shared-tag baseline. No end-to-end CPU claim follows.
A decoder must maintain the actual cache updates for each spelling,
including the absence of a push for tag zero. Equivalence here is for
a complete stream, not an arbitrary continuation observing the cache.

## Reproduce

`lake exe Tiles` checks all available spellings by building and
measuring the actual bit words, independently of the price expression.
The grid combines small distances, powers of two with neighbors,
every copy band endpoint and window limits. There were 18,796 legal
pairs. The selector chose full tags 6,775 times, cache tags 3,378
times and implicit distance 8,643 times. Padded lengths tied despite
distinct bit lengths for 10,269 cases with all candidate bit lengths
distinct. Against `Split.packPair`, 17,690 improved, none regressed,
and the total saving over one stream per pair was 128,256 bytes. The
largest selected stream in this sample was 20 bytes. The proven upper
bound is 22.

Use [the pinned Canterbury prefixes](Corpus.md) and Brotli CLI 1.2.0.
All 44 vectors per writer passed both decoders. The first two rows
include the cases immediately on either side of the minimum-copy cutoff.

| d | n | Split bytes | Fused bytes | Final bytes |
|---:|---:|---:|---:|---:|
| 2,048 | 2,049 | 16 | 16 | 13 |
| 2,048 | 2,050 | 22 | 13 | 13 |
| 2,048 | 4,096 | 14 | 14 | 14 |
| 2,048 | 4,097 | 14 | 14 | 14 |

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.head; do
  cat "$f" "$f" "$f" > "$f.repeat"
  for n in 2049 2050 4096 4097; do
    head -c "$n" "$f.repeat" > "$f.expected"
    for mode in br-split br-fused br-repeat; do
      "$v" "$mode" 2048 "$n" < "$f" > "$f.test.br"
      brotli -dc -D "$f" < "$f.test.br" | cmp - "$f.expected"
      "$v" unbr-dict raw "$f" "$n" < "$f.test.br" | cmp - "$f.expected"
    done
  done
  { cat "$f"; head -c 500 /dev/zero; } > "$f.pad"
  "$v" br-padded 2048 500 0 < "$f" | brotli -dc -D "$f" | cmp - "$f.pad"
done
```

All 11 padding vectors also passed external decoding. A second survey
used the last d bytes of alice29.txt at distances 1, 2, 3, 4, 7, 11,
16, 17, 511, 512, 2,048, 65,520, 65,521, 65,536 and 70,000. Repeat
the suffix as needed and take d+r bytes for each r in 1, 2, 69, 70
and 1,100. Both `br-fused` and `br-repeat` passed all 75 external
checks. `lake test` also tests odd offsets in longer prefixes, credit
cuts, individual enabled modes and arbitrary padding. A finite vector
set does not establish universal interoperability.
