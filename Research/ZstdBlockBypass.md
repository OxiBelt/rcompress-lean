# Detecting when a Zstandard block is already minimal

The [rewrite](ZstdBlockPatch.md) is exact on every properly
framed block. A general-purpose transducer also needs a
low-work path for blocks that do not benefit from it.

## Detection

Given the compressed payload start and extent, inspect
at most five bytes. Use [AliasPeek](../RCompress/Algorithms/AliasPeek.lean)
to recover literal header meaning and the number d of
header bytes. If the header cannot be read or if the
declared extent crosses the block end, predict zero.
Otherwise sample at most two bytes at d + packed length.
The predicted saving is

```text
d − shortest_literal_header_width + sequence_prefix_saving
```

For the last term, [AliasCount](../RCompress/Algorithms/AliasCount.lean)
shows that only the two-byte prefix matters.
[BlockForecast](../RCompress/Cost/BlockForecast.lean)
proves exact agreement with the total block-length
difference, including for payloads with invalid entropy
data. An indexed array interval uses at most seven
sampled octets, possibly including overlapping samples
on short payloads. Use checked address arithmetic. The
model uses natural numbers and clips both requests to
the source region. Only compressed blocks need probing.

A zero length saving would be insufficient if equally
short alternate byte strings were possible.
[LiteralUnique](../RCompress/Cost/LiteralUnique.lean)
reconstructs the entire original literal header from its
meaning and bit length, including the shared size bit on
a one-byte raw header. Together with count uniqueness
this proves [the zero-saving equivalence](../RCompress/Algorithms/BlockBypass.lean).
A zero prediction on a properly framed block permits
forwarding the original bytes, including the block header.
The predicate does not imply semantic validity. It can
also report zero for a malformed region.

## Negative result on existing encodings

`lake exe ZBypassStudy` checks all two-byte payloads,
plus prefixes of the [generated alternatives](ZstdBlockPatch.md)
with both count rules. The cursor is embedded at offset
three with extra trailing bytes. Of [71,560 checks](Data/ZBypass.txt),
70,569 required no change and 991 changed.

For the [workload results](Data/ZBypassCorpus.csv) use
the [previously qualified files](ZstdRetarget.md). The
following commands regenerate the table and compare
every output using Zstandard CLI 1.5.7.

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/ZBypassStudy .research-cache/bypass \
  .research-cache/corpus/*.bin | cmp - Research/Data/ZBypassCorpus.csv
for file in .research-cache/bypass/*.zst
do
  base=${file##*/}
  name=.research-cache/corpus/${base%.bin.*}.bin
  zstd -qdc < "$file" | cmp - "$name"
done
```

All 55 input streams were already minimal in these fields.
They occupy 3,663,226 bytes with 826 blocks, of which 807
are compressed blocks. Their combined sample count is
5,649 bytes, excluding frame and block parsing and any
copying. This is a sum over the per-block **indexed** queries.
The harness separately materializes the blocks and applies
the complete rewrite to verify these predictions. It does
not perform a 5,649-byte end-to-end decode.

For inputs already produced by an encoder that guarantees
minimal fields, omit this transformation altogether. For
unknown sources an implementation could check the small
prefixes and forward unchanged ranges by reference. The
[sharp limits](ZstdRewriteSharp.md) describe possible
redundancy. They did not predict a single byte of saving
on this corpus.
