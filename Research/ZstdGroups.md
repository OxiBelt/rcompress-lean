# From LZ tokens to complete compressed Zstandard frames

This implementation connects the [bounded match parser](IndexedMatches.md),
[exact repeat-state optimizer](SequenceWire.md) and
[frame semantics](ZstdDecoder.md). The evaluated profile emits a single
frame with a 128 KiB window, no dictionary, checksum or content size.
It uses raw, RLE and compressed blocks. Compressed blocks have raw or
RLE literals and predefined sequence tables. The proof covers both
window interpretations and satisfies the HTTP window bound. The later
[trained literal engine](LiteralTrees.md) extends this interface to all
literal modes. Other sequence table modes remain separate research surfaces.

## A parser-independent contract

A [Group.Source](../RCompress/Formats/Zstd/Group.lean) supplies a total
function from the current block's bytes to tokens plus a proof they
expand to exactly those bytes from empty history. This implementation
uses a three-byte minimum match, window 131,071 and maximum length
131,072. Deliberately starting each search fresh makes the **parse**
independent of the previous block. The actual Zstandard decoder state
persists across blocks. `Copy.older` and `Expands.older` prove that adding
a prefix to the history preserves relative references, including
overlap. Future cross-block search requires a more general contract.

Gather literal bytes in order. Accumulate the literal count until a copy
consumes it. Emit its literal count, distance + 3 and match length. Leave
the final literal residue in the pool. The invariant in `gather` allows
an arbitrary pending literal prefix, already part of the LZ history and
still waiting to be emitted by the sequence machine. `projected` proves
the resulting execution from any older bytes and incoming repeat state.

For N block bytes, L literals and Q sequences, L + 3Q ≤ N. At 128 KiB
there are at most 43,690 sequences. Every nonempty sequence fits the
predefined alphabets. A length exactly 131,072 for the literal pool is
possible, but a single sequence cannot have that many leading literals.
[section_ok](../RCompress/Formats/Zstd/GroupSection.lean) proves that
the canonical section encoding succeeds. With zero sequences use the
zero count and preserve the previous tables.

## Decisions that change the state of the next block

For every proposed block, compute two lengths before emitting output.

1. Form the best raw or RLE block by the existing `selectBlock`.
2. Encode the compressed proposal. In priced mode use the five-state
   recurrence for explicit or repeat offsets, with the special final
   transition charge. Preserve the terminal repeat state of the
   **explicitly encoded proposal**. In either mode retain the previous
   literal tree. A nonempty section sets the three sequence tables to
   their predefined values.
3. Choose compressed only on a strict payload reduction. On a tie or
   loss use the plain block and the incoming decoder tracks unchanged.
   Never install the tracks of a discarded proposal. The three-byte
   block headers have equal sizes.

[GroupBlock](../RCompress/Formats/Zstd/GroupBlock.lean) separates
semantic correctness of an offer from the wire size limit. The selector
discharges that limit by comparison with the plain block. An oversized
trial is harmless if it is never transmitted. The peak scratch budget
must account for a trial before its size is known.

A 16-byte [kernel-checked example](../RCompress/Experiments/BlockSwitch.lean)
is four copies each of 0, 1, 2 and 0. With 32 buckets and depth 12,
the original choice is a 19-byte raw block leaving (1,4,8). Repricing
changes the outcome to an 18-byte compressed block leaving (12,1,1).
An induction that assumes identical states at every boundary fails.
Reproduce the bounded search with `lake exe GroupStudy --switch`.

**Cross-state dominance.** `Covers A B` compares A's proposal from
*any* incoming tracks with B's proposal from *any other* incoming
tracks on the same block. The explicit encoder uses no repeat codes
and its payload length is independent of the incoming tracks. The
fixed-endpoint optimizer can always use the explicit path, so it has
this stronger property against the explicit encoder. Taking the
minimum with the plain option preserves it. An engine that tries
two proposals and keeps the smaller also preserves any such guarantee
provided by either one. This argument does not establish a global
minimum over changing endpoints, parse choices and entropy modes.

[GroupStream](../RCompress/Formats/Zstd/GroupStream.lean) lifts the
bound to whole frames by induction with two independent incoming
states. `repricing` proves that the priced frame is never longer at
a fixed parser and block width. `plain_bound` compares every engine
at 128 KiB with the earlier raw/RLE frame encoder. `roundtrip` proves
that both window profiles decode the emitted bytes given sufficient
output credit. `emit_spec` equates the tail-recursive builder and the
forward semantic plan.

## Work, space and streaming

Clip the requested block width B into [1,131072]. Let K be the greater
of one and the ceiling of N/B for the full input N. The plan emits
exactly K blocks, even on empty input. `bound` proves an upper bound
of 6 + N + 3K wire bytes. The Lean prototype materializes the source,
block list, trial bit lists and output. The dependency bound of one
input block for parsing assumes a caller that can signal end of input.
The experiment records input granularity separately from wall-clock
delay. A writer requiring lookahead for the last flag must charge it.

For a block of n bytes, T greedy tokens and depth D, `greedy_cost`
bounds tested chain entries plus byte comparisons by D(n + 4T).
The parser has linear work for a fixed depth. Each live repeat label
tests four values. [audit_ok and checks_bound](../RCompress/Cost/Group.lean)
account for duplicate slots and prove at most 20Q tests. The earlier
five-slot bound applies to live labels. Traceback lists can grow
linearly in Q. The reference FSE encoder still searches up to one
predefined table per column per sequence. It builds the payload
backwards. These bounds do not measure machine instructions.

## Evidence and Pareto interpretation

[All 66 rows](Data/ZstdGroups.csv) use the same 11 original files,
depth 16 and S = min(B,65536) buckets. Each file has six plans.
Wire sizes include all headers. Totals are a cross-check only.

| Block bytes | Explicit bytes | Priced bytes |
|---:|---:|---:|
| 4,096 | 1,286,875 | 1,228,647 |
| 32,768 | 1,172,445 | 1,075,707 |
| 131,072 | 1,119,399 | 1,022,977 |

Each file's frontier minimizes six independent coordinates.

* Frame bytes.
* Search entries plus byte probes, excluding table setup.
* Alias value tests before filtering, including discarded compressed offers.
* Estimated 16-lane decoder rounds. In a compressed block scalar literals
  take one each and copies take ceiling(length/min(16,distance)). Raw
  and RLE blocks use ceiling(bytes/16), assuming direct bulk moves.
* Maximum input block extent, min(B,N).
* A logical reservation for S heads, two cells per possible indexed
  byte, Qmax sequence slots and, for priced plans, 5Qmax traceback slots
  plus 20 transient candidates. Qmax is the largest attempted block
  sequence count in the file. This is a comparison of those structures,
  excluding other storage and allocator overhead.

64 of 66 plans survive. On ptt5 the respective 32 KiB choices dominate
the 128 KiB choices. Priced output drops from 74,349 to 73,302 bytes
with the smaller width. On kennedy.xls the 128 KiB choice instead
saves 94,042 bytes by repricing, at 1,062,468 alias tests. On alice29.txt
the same choice saves only 49 bytes at 98,228 tests. Investigate a
certified bypass for sequences with forced offsets. No CPU throughput
comparison follows from these figures.

`lake test` checks 1,615 projections of all valid parses of binary words
up to eight bytes and 1,765 assignments reaching the required endpoint.
It exercises empty input, equality and overrun of output limits,
truncation, mixtures of plain and coded blocks and portfolio selection.
[MaxSequences](../RCompress/Experiments/MaxSequences.lean) proves the
bound attainable with two literals and 43,690 copies at distance one.
The resulting streams are 92,858 and 81,936 bytes including framing.
These two and all 66 corpus streams passed the Lean decoder and the
Zstandard 1.5.7 CLI. This is interoperability evidence for these vectors.

## Reproduce

Use the [corpus setup](Corpus.md) and run from the repository root.

```bash
set -euo pipefail
lake build
v="$PWD/.lake/build/bin/Vectors"
.lake/build/bin/GroupStudy .research-cache/corpus/*.bin > .research-cache/groups.csv
cmp .research-cache/groups.csv Research/Data/ZstdGroups.csv
cd .research-cache/corpus
tail -n +2 ../groups.csv | while IFS=, read -r f n b d mode bytes rest; do
  wire="$f.group-$mode-$b-$d.zst"
  timeout 120 "$v" zstd-code "$mode" "$b" "$d" < "$f" > "$wire"
  test "$(wc -c < "$wire")" -eq "$bytes"
  "$v" unzstd 1100000 < "$wire" | cmp - "$f"
  zstd -qdc < "$wire" | cmp - "$f"
done
"$v" zstd-max source </dev/null > ../max-source
for m in direct priced; do
  "$v" zstd-max "$m" </dev/null > "../max-$m.zst"
  "$v" unzstd 131072 < "../max-$m.zst" | cmp - ../max-source
  zstd -qdc < "../max-$m.zst" | cmp - ../max-source
done
```
