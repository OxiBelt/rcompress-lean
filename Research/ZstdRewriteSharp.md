# Accepted series approaching both savings limits

## Witnesses

This closes the tightness question for the
[normalization bounds](ZstdRewriteLimits.md). Every
construction uses a six-byte Zstandard frame header with
a 128 KiB window and no declared content size. In every
compressed block a three-byte raw-literal header spells
zero literals and a two-byte count admits a one-byte
alternative. The [generator](../RCompress/Experiments/RatioInputs.lean)
includes the physical block headers in all sizes.

**Default.** Seed the history with four zeros using one
RLE block. In the first compressed block send three
single-symbol RLE tables. Use Repeat mode for all three
tables in each later block. Every sequence has literal
length zero, offset value one and match length three.
The first two repeat slots switch positions, alternating
distances four and one. Both distances are available,
and all copied bytes are zero. The entropy stream here
is just the reverse-stream marker. A repeated block
costs ten bytes, or seven after normalization.

[RatioMatch](../RCompress/Experiments/RatioMatch.lean)
checks the actual tables, marker, overlapping copies
and transitions. [RatioRuns](../RCompress/Experiments/RatioRuns.lean)
carries this state through any number of blocks.
[RatioSeries](../RCompress/Experiments/RatioSeries.lean)
completes the physical frame grammar and the HTTP-profile
decode proof. For parameter n ≥ 0 there are n+1 repeated
blocks after the setup. The result is 10+3n zeros.

**Numeric zero.** Each compressed block contains no
sequences and changes no state. Use n+1 such blocks.
A block costs eight bytes, or five in the default-reader
result. A separate variant prepends a four-byte RLE
block producing four zeros. The two source variants
require the explicit numeric-zero interpretation.

## Exact limits

Let U and V be the lengths before and after rewriting.
[RatioSharp](../RCompress/Cost/RatioSharp.lean) and
[RatioNonempty](../RCompress/Cost/RatioNonempty.lean)
prove the following identities.

| Family | U | V | Scaled excess |
|---|---:|---:|---:|
| Default | 33+10n | 27+7n | 10V − 7U = 39 |
| Numeric, zero output | 14+8n | 11+5n | 8V − 5U = 18 |
| Numeric, four output bytes | 18+8n | 15+5n | 8V − 5U = 30 |

For any positive integer d, the proofs give an input with
scaled excess divided by U below 1/d. Thus no smaller
universal percentage ceiling is possible in the respective
rule. This statement concerns the saving on the encoded
input. Generating such redundant headers in an encoder
would waste space. In particular the empty-output example
has no finite compressed-to-uncompressed size ratio.

## Tests

`lake exe ZTightStudy .lake/ztight` generates
[33 pairs](Data/ZTight.csv) including parameter 1,023 in
each family. The Lean test checks the independently
computed lengths, decoded outputs and stability of the
shortest spelling. Zstandard CLI 1.5.7 recovered the
expected output for [all 66 files](Data/ZTightCLI.csv),
including the inputs that use numeric zero.

```bash
set -eo pipefail
export LC_ALL=C
{
  echo "file,result"
  for f in .lake/ztight/*.zst
  do
    if zstd -qdc < "$f" > .lake/ztight/recovered 2> .lake/ztight/log
    then
      cmp .lake/ztight/recovered "${f%-*}.bin"
      echo "${f##*/},equal"
    else
      test ! -s .lake/ztight/recovered
      echo "${f##*/},rejected"
    fi
  done
} | cmp - Research/Data/ZTightCLI.csv
```
