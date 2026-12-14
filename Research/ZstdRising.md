# A wire family attaining the maximum number of points

Can the [n+1 header bound](ZstdSavings.md) actually occur on
an accepted sequence of standard frames, or only on abstract
requests? It is attainable for every positive n with
n+1024 ≤ 8,388,608, keeping even the HTTP window constraint.

## Construction

For i from 0 through n−1, generate a frame with declared
window 1024 and a four-byte content-size field carrying
1025+i. Use only length-1024 RLE blocks emitting zeros,
followed by a final RLE block of length one through 1024.
Specifically, emit `1+floor(i/1024)` full nonterminal
blocks, then `1+(i mod 1024)` zeros in the terminal block.
Each RLE block needs four bytes. There is no dictionary,
entropy state, checksum or skippable data.

[RisingFrames](../RCompress/Experiments/RisingFrames.lean)
proves exact wire and output sizes, semantics and resource
projection. The overall body floor for each frame is 1024.
[RisingSeries](../RCompress/Experiments/RisingSeries.lean)
proves the collector accepts the concatenation at the exact
output credit and produces exactly the ordered header requests
used by the extremal theorem. The plan has n entries and its
complete wire frontier has n+1 points.

Preserve content-size disclosure in all frames. At the
minimum peak, use counted headers. As the global cap goes
up by one byte, the next frame can use the contiguous
single-segment form and avoid a descriptor byte. Larger
content sizes can change the required size-field width.
Both forms move together. The marginal one-byte change
continues to hold.

## Execution and limitations

Run `lake exe ZRiseStudy .lake/rising` to generate the
[instances and outputs](Data/ZRising.csv). The kernel proof
is general. The experiment checks every bill on samples up
to 4,096 frames. The sample maximum has 98,304 source bytes
and a 12,584,960-byte decoded output. Its 4,097 frontier
points span 86,016 to 90,112 encoded bytes.

For the seven smallest series, through 64 frames, the
harness emits all 134 selected wires and checks them against
the expected zeros using the Lean ring decoder. Zstandard CLI
1.5.7 also decoded every emitted wire.

```bash
set -eo pipefail
for file in .lake/rising/*.zst
do
  zstd -qdc < "$file" | cmp - "${file%-*}.bin"
done
```

The largest mathematical instance was never materialized.
Input and output sizes increase quadratically once the number
of blocks per frame grows with i. The lower bound is on
**distinct reported bills for a fixed number of frames**.
It is not a lower bound for a fixed compressed size, a claim
of incompressibility of zeros, or an argument for materializing
each possible rewrite. Retain the price curve and instantiate
only the selected cap in a user-facing pipeline.
