# The first unavoidable loss is at 39 bytes

## A threshold result for a precise grammar

For every input through 38 bytes, positive width and complete
coverage at the chosen history allowance, [repricing the bit
frontier](ZstdFrameRegret.md) recovers the physical frontier.
At length 39 this is no longer universal. Use the [threshold
source](ZstdEscapeWitness.md), width four and full history.

[EarliestLoss](../RCompress/Formats/Zstd/Joint/EarliestLoss.lean) proves that (277 bits,10 issues) dominates every
attainable bit price, using both the enumerated lower bound
and legal output width. It forces every complete bit solver's
chosen path to equal the unique 277-bit parse. Its compressed
payload is no smaller than plain. Repricing and escaping can
therefore retain only a 48-byte frame with ten issues.

The alternative parse at distance five attains 38 payload
bytes and ten issues. No legal block has fewer bytes or
fewer output issues. Every complete solver satisfying the
physical comparison interface must include the resulting
47-byte, ten-issue frame price. Thus 39 is the first length
at which **any tie policy** for a complete variable-bit
frontier can be forced to miss an efficient physical pair.
The claim assumes explicit offsets, predefined tables, the
fixed literal and plain choices and the stated frame header.

## Wire replay

[ZSharpStudy](../ZSharpStudy.lean) emits the three known candidates and the solver's
choice with full frame bytes in [ZSharp](Data/ZSharp.csv). Reproduce with `lake exe ZSharpStudy | cmp - Research/Data/ZSharp.csv`.
Each file decoded to the same 39 bytes with the Lean reader
and Zstandard CLI 1.5.7. Recheck the external vectors with

```sh
set -eo pipefail
for f in .lake/joint-zstd-regret/*.zst
do
  zstd -qdc < "$f" | cmp - .lake/joint-zstd-regret/source.bin
done
```

The single byte distinguishes two objectives. No cycle
performance claim follows.
