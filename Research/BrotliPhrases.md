# An indexed Brotli writer for arbitrary local LZ parses

[The literal writer](BrotliFlat.md) proved the final-insertion
structure and the [training study](BrotliTraining.md) optimized
its alphabet. This layer permits an arbitrary number of local
copies, including overlap. It connects the independent
[LZ relation](../RCompress/Spec/LZ.lean) to [RFC 7932 §§4–5](https://www.rfc-editor.org/rfc/rfc7932.html#section-4)
and the [stream grammar](BrotliStreams.md).

## Contract

Use `Brotli.Encode.compress` with a certified source and pipeline,
a normal WBITS value from 10 to 24 and an input of 1 through 2^24
bytes. It emits one final compressed meta-block. Each category
uses one type. Literal and distance contexts each select one tree.
The underlying decoder handles more forms. This writer intentionally
isolates local matching, event coding and scheduling. It does not
select static transformations, shared sources, block switches or
multiple context trees. The adaptive wrapper compares final byte
length with the stored control and uses that control on a tie or
outside the single-block range.

[PhraseEncode](../RCompress/Formats/Brotli/PhraseEncode.lean) exposes
the pipeline contract. The `result` theorem includes existence of a
coded stream, exact output and the adaptive byte minimum.
`roundtrip` composes the adaptive writer with the verified decoder.
The baseline encodes every real distance numerically. Its terminal
copy length, if one is needed, is two. The general packet theorem
allows recent codes, implicit distances and other valid unused
terminal copy lengths.

## Proof and execution order

1. [Phrase](../RCompress/Spec/Phrase.lean) groups a maximal consecutive
   literal run with its following copy. Keep a nonempty final run as
   an insertion. Never invent a zero-size last command. Flattening
   recovers exactly the input tokens. The grouping preserves the
   overlap relation on the completed output. The executable uses
   the proved tail-recursive alternative with reversed accumulators.
2. Fix NPOSTFIX and the direct field. [DistancePlan](../RCompress/Formats/Brotli/DistancePlan.lean)
   proves all 64 normal configurations cover every permitted local
   distance. Their alphabet sizes range from 64 to 520. Let D be
   NDIRECT and S the postfix scale. A direct distance at most D
   uses tag 15+d. Otherwise use x = d−D−1, separate x mod S, and
   take the top pair of bits of floor(x/S)+4 to select the band.
   [NumericUnique](../RCompress/Spec/NumericUnique.lean) proves the
   reverse direction. No other tag at or above 16 with legal extras
   can name the same distance. The ordinary numeric ceiling is
   D + (2^26−4)S.
3. [Spelling](../RCompress/Spec/Spelling.lean) records the choice of
   command and distance independently of token discovery. A hidden
   distance on a real copy requires code zero and the command's
   implicit-distance subrange. A terminal insertion carries no real
   reference, even if its length code specifies an ignored copy.
   Record the recent history update for each real copy. Derive
   the three event streams from the chosen packets. A tail
   contributes a command and no distance event.
4. [PhraseBooks](../RCompress/Formats/Brotli/PhraseBooks.lean) checks
   the 13 control bits and three prefix books. [DirectPackets](../RCompress/Algorithms/DirectPackets.lean)
   constructs the numerical spelling and trains each book. Empty
   event lists still need a wire book. [PacketWire](../RCompress/Formats/Brotli/PacketWire.lean),
   [WireDistance](../RCompress/Formats/Brotli/WireDistance.lean) and
   [WirePacket](../RCompress/Formats/Brotli/WirePacket.lean) prove
   cursor consumption with arbitrary suffixes.
5. [PhraseBody](../RCompress/Formats/Brotli/PhraseBody.lean) proves
   equality of final bytes and recent history for any covered
   schedule. [PhraseStream](../RCompress/Formats/Brotli/PhraseStream.lean)
   proves the whole stream, including zero padding, and supplies
   a verified indexed source. No step chooses replay data by
   inspecting the intended output in the executable decoder.

## Exact prices and bounded emission

[PhrasePrice](../RCompress/Cost/PhrasePrice.lean) sums window bits,
final header, controls, each tree plus event data, the two
command-length extras and distance extra bits. Round once at
the stream end. The count is exact even when a singleton word or
a hidden distance costs zero bits.

The three caches combined need at most 1,480 entries of up to
15 bits each. The two length extras total at most 48 bits. A
distance plus extras fits 39. A prefix and length extras together
can exceed the safe unconditional push size of 57 bits at
capacity 64. [JoinedPush](../RCompress/Pipeline/JoinedPush.lean)
first determines the scalar drain for the initial field. It then
fuses the pair only if both fit. Otherwise it drains between them.
The result preserves the entire scalar writer state. This is
stronger than equality after final flushing.

[PacketFields](../RCompress/Pipeline/PacketFields.lean),
[PacketWriter](../RCompress/Pipeline/PacketWriter.lean) and
[PacketFold](../RCompress/Pipeline/PacketFold.lean) connect those
representations to the wire. After every packet the logical pending
width is at most 64. Input, output, the match index and packet lists
are outside the pending reservoir bound. The reference encoder
retains those lists through training. It has no constant-space claim.

[PacketCharge](../RCompress/Cost/PacketCharge.lean) bounds trained
event costs by comparison with uniformly priced literals, commands
and distances at 8, 10 and 10 bits. Charge at most the insert
length for insert extras and at most copy length minus two for
copy extras. A real command with i inserted and k copied bytes
then costs at most 9i + k + 42, at most 22(i+k) since k ≥ 2.
A terminal insertion can add a one-time allowance of 34 bits.
[PhraseEnvelope](../RCompress/Cost/PhraseEnvelope.lean) combines
these costs with three header bounds totaling 6,034 bits, at most
seven window bits, 28 final header bits and 13 controls. The
resulting 6,116 + 22n bound applies to either training method on
any valid local schedule. It is conservative. In a future port
also compare with stored bytes before allocating an output buffer.

## Per-file evidence

[PhraseStudy](../PhraseStudy.lean) uses the [Canterbury corpus](Corpus.md),
65,536 hash slots and zero postfix and direct fields. Vary the
normal window exponent between 16 and 22, minimum match length
between three and four, search depth among 1, 8 and 32, and
the training method between payload-only and depth sweep.
[The measurements](Data/Phrases.csv) include overlapping matches,
different classes of price, and guarded and plain byte-pair probes.
The guarded count is the indexed matcher's abstract comparison
measure from [Greedy](../RCompress/Cost/Greedy.lean). A guard can
add a comparison even if it never saves one.

The [frontier table](Data/PhraseFrontiers.csv) minimizes bytes,
index visits, guarded probes, number of data symbols, usable
history (lesser of window and file size), and number of feasible
training caps attempted across all three books. Equal points
survive. Of 264 configurations, 219 are nondominated **within
their own input**. These are logical counters. They do not price
hash construction, symbol-dependent branches, actual allocation,
decoder instruction counts or native latency.

These totals use WBITS 22, minimum match four and depth-swept training.

| Depth | Total bytes | Index visits | Guarded probes | Plain probes | Literal events | Commands |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 864,709 | 571,631 | 3,758,217 | 3,745,180 | 363,933 | 295,114 |
| 8 | 787,563 | 2,661,349 | 7,934,703 | 18,530,720 | 198,802 | 286,925 |
| 32 | 757,176 | 7,696,262 | 15,337,720 | 55,472,121 | 167,925 | 271,352 |

Payload-only training at depth eight yields 787,630 bytes. It
tries 33 fits across the 11 sources while the depth sweep tries
309. This isolates a small header gain from the much larger effect
of match discovery. The 2,810,784 original bytes gave 1,313,119
bytes in the [trained literal-only study](BrotliTraining.md).

**Negative result.** Across 66 matched sweep comparisons the larger
window grew 30 files, shrank 16 and tied on 20. At depth one and
minimum match three, ptt5 grew from 61,827 to 63,781 bytes.
Literal count fell by 4,943 but command count rose by 1,740,
distance words cost 13,692 additional bits and extras grew by
31,754 bits. Revisit greedy decisions when retuning the window.
No real-world speed follows from any of these size or probe counts.

## Replay

```bash
set -euo pipefail
export LC_ALL=C
lake build Vectors PhraseStudy
v=.lake/build/bin/Vectors
exe=.lake/build/bin/PhraseStudy
$exe --oracle
$exe --vectors .lake/phrase-vectors
for f in .lake/phrase-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/phrases.csv
    if [ "$first" = yes ]; then head -1 .lake/phrases.csv; first=no; fi
    tail -n+2 .lake/phrases.csv
    for mode in br-lz br-lz-auto
    do
      $v "$mode" < "$f" > .lake/phrases.br
      brotli -dc .lake/phrases.br | cmp - "$f"
      $v unbr 1100000 < .lake/phrases.br | cmp - "$f"
    done
  done
} | cmp - Research/Data/Phrases.csv
$exe --frontier Research/Data/Phrases.csv | cmp - Research/Data/PhraseFrontiers.csv
```

Both CLI modes use WBITS 22, minimum match four, 65,536 slots,
depth eight and both distance controls zero. The first forces
a coded block with payload training. The second uses the depth
sweep with a stored fallback. All 22 whole-file encodings and
64 parameter fixtures passed Lean and Brotli CLI 1.2.0 decoding.
The numerical study tests 35,880 code/extra/distance triples,
including the first, middle and last extra values. Packet tests
also exercise all three spellings of an overlapping distance-four
copy, budget rejection and empty input.
