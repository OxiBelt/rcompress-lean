# Handoff · Inverting a zero-bit Brotli command loop

**Question.** Can the block length carry the repetition count so the
encoder pays no per-command payload bits? The [single-insertion
writer](BrotliStreams.md) pays up to 24 extra insertion bits. An
alternative can repeat a shorter command indefinitely, but an
arithmetic feasibility test is needed. An incorrect residual can cause
an overrun even when every codebook is valid.

This study concerns identical-byte inputs, one final compressed
meta-block, WBITS 16 and default initial state. It follows
[RFC 7932 §§5–10](https://www.rfc-editor.org/rfc/rfc7932.html#section-5).
All theorems are in `RCompress.Brotli.Uniform` or its `Tile` namespace.
No claim of historical priority is needed for the construction.

## Derivation and wire format

Use three singleton books. Choose NPOSTFIX = 0 and NDIRECT = 1.
The literal is b, the command is explicit with i inserted and j copied,
and distance tag 16 always means distance 1. In contrast, a short
distance derived from the original recent-offset cache can change after
the first push. Never depend on that cache for the seed. Introducing one
direct distance grows the distance alphabet from 64 to 65 symbols and
costs one additional header bit. It eliminates the usual distance tail
on every repetition.

Choose 1 ≤ i ≤ 5 and 2 ≤ j ≤ 9 so there are no length tails. Every
insertion establishes a new b, which makes even an overlapping copy
unconditionally legal. The distance cache updates normally. Each
full command emits p = i+j bytes. A last command may also end at the
insertion when it fills the block. There is no partial last copy.

```text
ordinary stream    WBITS(16) | ISLAST=1 | ISLASTEMPTY=0 | MNIBBLES | MLEN−1
control fields     00000 1 0000000           in consumption order
literal book       simple, one symbol b      12 bits
command book       simple, combined tag      14 bits
distance book      simple, tag 16            11 bits
payload            zero bits
final padding      shortest zero fill
```

The total before padding is 71 + 4e where e is the number of
additional nibbles. It costs 9 bytes through 65,536 and 10 bytes
thereafter. `emit_size` proves this. `stream_iff` proves, for every
legal tile, n, b and candidate output, that this exact wire word
represents that output iff

```text
n mod p is 0 or i, and the output is n copies of b.
```

In particular, malformed residuals cannot be salvaged by consuming
the padding. `copy_seed` proves the history equation directly.
`execute` constructs the inductive body from a sequence of tiles.
`Applies.unique` and `necessary` force each full transition in the
other direction, using the same instruction on an arbitrary suffix.
`Covers` is the independent empty, final-insertion and full-step
relation. `covers_iff` recovers both the modular test and the unique
command count ⌈n/p⌉. Excluding i = 0 is essential to the independent
seed argument.

## Bounded synthesis

Enumerating all 40 tiles is unnecessary. For each period from 14 down
to 3, compute r = n mod p. If r is nonzero, the only possible i is r.
Otherwise choose any integer in

```text
max(1, p−9) ≤ i ≤ min(5, p−2).
```

Recover j = p−i and test its bounds. The first hit minimizes command
count since the ceiling is monotone in the period. `period_sound`,
`representative`, `best_exact` and `best_optimal` prove these facts.
`shortest` uses this witness and falls back to one long insertion.
`no_longer` and `byte_optimal` prove byte optimality among the 40
tiles and the single insertion. The latter may tie with fewer commands.
Compare against `storedSize` when selecting the final stream. For
n = 1, the stored form still wins.

The query requires at most 12 residue tests and one recovery of an
instruction, with constant state once n and b are known. A classification
pass over an arbitrary input remains necessary. Repetition can impose
many command dispatches on a decoder without the specialization below.
For n = 16,777,216 the fewest possible tiled dispatches are 1,398,102.
A smaller stream can therefore be undesirable under a latency objective.

## Completeness limits

For p from 3 through 7, failure forces n mod p = p−1. The residues
modulo 4 and 3 then force 7 modulo 8 and 8 modulo 9 if those periods
also fail. Taking the least common multiple forces 2,520 to divide n+1.
That alone eliminates periods 10, 12 and 14 as well. The remaining
requirements are

```text
n mod 11 outside {0,2,3,4,5}
n mod 13 outside {0,4,5}.
```

`gap_iff` proves this characterization. The first miss is 5,039.
The seemingly plausible 2,519 is covered by period 11. Use
`misses_iff` and `misses_nodup` to reduce the residue census to
143 candidates with 60 distinct failures per 360,360 lengths.
`exceptions_iff`, `exceptions_distinct` and `exceptions_size` prove
exactly 2,796 distinct gaps in the legal nonempty range. Thus
16,774,420 lengths support the short spelling. These results apply to
the specified direct-distance singleton family. Other codebooks or
dictionary assumptions may have different gaps.

## Workload-specific trade-offs

`Tile.Price` charges fixed setup F, output stores O, command dispatch D,
reference startup R, literal work L and copy work C. With k = ⌈n/p⌉
and h = ki, the work coordinate in the cost triple is

```text
F + nO + kD + floor(n/p) R + hL + (n−h) C.
```

The other coordinates are padded wire bits and maximum required
backward distance. `inserted_eq` accounts for the omitted copy.
For a fixed p, if r = 0 and L < C, choose the upper endpoint for i.
Otherwise retain the lower endpoint or the forced residual. The
linear slope theorem proves dominance even for zero or equal prices.
`exact_frontier` proves equality of attainable Pareto frontiers after
this reduction for every n and price vector. `bound` proves at most
12 retained schedules. This is a decoder model for tiled forms only.
It excludes encoder classification, code generation, probe setup,
cache behavior and allocation. The dispatch-minimal search alone
does not preserve all price optima.

Selected Lean results for n = 65,536, all 9 bytes and distance 1

| Profile (F,D,R,L,C,O) | i | j | Commands | Modeled work |
|---|---:|---:|---:|---:|
| Literal-heavy (20,4,2,8,1,1) | 1 | 7 | 8,192 | 237,588 |
| Copy-heavy (20,4,2,1,8,1) | 4 | 2 | 10,923 | 349,536 |
| Dispatch-heavy (20,32,8,1,1,1) | 4 | 8 | 5,462 | 349,564 |

Rows have different prices. Do not compare work numbers across rows.

## Speculative inverse

`probe` first checks for a fourteenth byte. On shorter inputs it
speculatively reads the length, skips 17 bits to the literal and four
more after the literal to the combined tag. Recover a tile from the tag.
Check the full byte string, including control fields and padding, against
a feasible tile spelling or the canonical long insertion. `probe_iff`
proves exact recognition of the two families. A hit above the caller's
credit fails before allocation. A hit within budget issues one fill,
and a miss falls back to the ordinary grammar. `fast_eq` proves equality
for every input and cap, including malformed and noncanonical streams.
`probe_shortest` proves acceleration coverage of every encoder result
in the legal domain.

The constant-size probe inspects at most 14 bytes, including the length
guard. It unpacks at most 13. On a hit the remaining work is writing n
bytes. The optimization removes repeated parsing, book construction and
dispatch, while retaining linear output work. For an incremental or
multi-block variant preserve the recent-offset cache, history and
exact suffix. A fill alone is valid here because the sole block ends
the stream. Hardware speed, classifier hit rates and fallback overhead
are open questions.

## Reproduce

`lake exe Tiles` constructs a forward minimum-count table by extending
commands and marking both possible endpoints, without modular tests.
It agrees on all 360,360 positive lengths in one period. The inverse
took 1,202,160 period probes. Against one long insertion, 360,283
lengths saved space, totaling 1,056,180 bytes for one stream of each
length. The full and reduced price frontiers matched in 3,093 cases.
`lake test` checks all 40 instructions over lengths 1–47, mutations
and shortcut budget handling.

Brotli 1.2.0 and the Lean shortcut both reproduced all 35 following
vectors. Gap 5,039 used 11 bytes, gap 360,359 used 13 and 16 MiB used
10. Run in an ignored scratch directory with the vector executable
available on the path.

```bash
set -euo pipefail
for n in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 255 256 257 \
         2519 5038 5039 5040 65535 65536 65537 360359 360360 360361 \
         1048576 1048577 16777215 16777216; do
  head -c "$n" /dev/zero > tile.zeros
  Vectors br-tile 0 "$n" </dev/null > tile.br
  brotli -dc < tile.br | cmp - tile.zeros
  Vectors unbr-fast "$n" < tile.br | cmp - tile.zeros
done
```

`Vectors br-best` classifies arbitrary stdin and compares the synthesized
result with stored data. Use `br-tile` with a byte and length to isolate
the compressed family.
