# Sharp bit limits for Brotli coding headers

How long can a decoder have to wait before an entire coding header
is readable? This study concerns the grammar beginning with the
literal block-type count and ending with the final distance tree.
It excludes the window and preceding meta-block length, and includes
all three kinds of block switching, both context maps and every
prefix book. Each maximum below occurs inside a complete stream.

| Grammar | Largest active distance index plus one | Header bits | Whole witness bytes |
| --- | ---: | ---: | ---: |
| Ordinary Brotli | 520 | 2,219,074 | 284,100 |
| Extended with the explicit 31-bit restriction | 544 | 2,249,794 | 287,941 |
| Extended, full modeled range | 1,056 | 2,905,154 | 369,861 |

The middle row is an explicit [implementation profile](BrotliCutoff.md).
Only the last two rows use the extended alphabet. The nominal
distance alphabet at the largest parameters is 1,128 there.
Simple symbol IDs retain their nominal bit width even when the
allowed support is shorter.

## A single prefix description

For an advertised alphabet of n positions with active indices
strictly below k, the longest complete accepted description has

    72 + 5k bits, for 2 ≤ k ≤ n ≤ 2,048.

This range covers all alphabets used by the two formats here.
The theorem allows symbols that are never selected in the body.

1. Simple syntax uses a two-bit mode, two-bit count, at most four
   IDs of at most eleven bits each and an optional shape bit.
   Complex syntax uses two mode bits followed by up to eighteen
   coded auxiliary widths.
2. Each auxiliary width field costs at most four bits. At 71 or
   72 bits all eighteen positions must be present, with at most
   one field costing three and the others four. A four-bit width
   contributes either one or sixteen units of Kraft mass in the
   32-unit scale, and a three-bit width contributes eight.
   The resulting mass has form 18 + 7e + 15m for e in {0,1}.
   It cannot be 32. Thus a complete regular auxiliary code uses
   at most 70 field bits. See [FieldMaximum](../RCompress/Cost/FieldMaximum.lean).
3. Each direct main width costs at most five bits. A repeat field
   can cost eight, but it contributes at least three positions.
   The proof tracks that a previous run amount is zero or at least
   three. An arbitrary unreachable previous amount of two would
   break this argument. A singleton auxiliary tree charges no
   symbol bits and at most three extra bits per operation. Even
   allowing all 72 field bits in that case fits the overall bound.
   [LengthMaximum](../RCompress/Cost/LengthMaximum.lean) proves the
   accounting against accepted operation sequences.
4. The existing support-cutoff equivalence shortens only the complex
   description. [PrefixMaximum](../RCompress/Cost/PrefixMaximum.lean)
   handles both forms. The witness assigns width two to auxiliary
   symbols 16 and 17 and width five to all sixteen direct symbols.
   It transmits every main width explicitly. This attains the
   maximum for **any** complete closed main width list of length
   k, including a pair of one-bit leaves at opposite ends.
   See [PrefixPeak](../RCompress/Experiments/PrefixPeak.lean).

For comparison, [optimal header synthesis](BrotliBooks.md) already
has an upper bound of 38 + 4k bits on the *shortest* spelling of
a complete explicit width list. A decoder cannot safely apply that
encoder-side limit to arbitrary input.

## Composition

Each category contributes at most 1,614 bits. Charge 11 for the
type count, 1,362 for a type tree with 258 positions, 202 for a
count tree with 26 positions, and 39 for the first count including
a 15-bit word and 24 extra bits. [CategoryLimit](../RCompress/Cost/CategoryLimit.lean)
also recovers the short-word facts needed by the later parser.

A context map with m entries has bound 1,438 + 15m. This includes
five bits for the run-length setting, the tree for up to 272
positions and one final move-to-front flag. An s-bit zero run has
length at least 2^s, enough to pay for s extra bits at the same
15-bit-per-output ceiling. [MapLimit](../RCompress/Cost/MapLimit.lean)
handles both map forms. Literal and distance maps have up to
16,384 and 1,024 entries respectively.

Write A(u) = 72 + 5u. With K the distance bound, the total is

    3 × 1614 + 6 + 512 + 2 × 11
    + (1438 + 15 × 16384) + (1438 + 15 × 1024)
    + 256 × (A(256) + A(704) + A(K)).

The six bits are the distance parameters, the 512 bits are literal
context modes and the two 11-bit fields give tree counts.
[CodingLimit](../RCompress/Cost/CodingLimit.lean) proves the bound,
recovers code and category invariants and checks the parameter
maxima. [NarrowPeak](../RCompress/Cost/NarrowPeak.lean) proves the
31-bit version separately.

## From a length maximum to a retry threshold

A parser that reports no complete production can discard the stream
as soon as its unread bit count reaches the applicable ceiling.
[ReadLimit](../RCompress/Core/ReadLimit.lean) proves that no further
bits can change this outcome. Conversely, every proper prefix
of an accepted grammar word must still be extendible. Thus no
smaller uniform bit threshold is sound for this entire retry unit.
[PeakDelay](../RCompress/Cost/PeakDelay.lean) makes the result
precise for individual books and the three coding grammars.

These are logical bit cuts. A particular byte-aligned stream can
miss the exact last-bit cut. The bound depends on the unit chosen for a retry. A reader that commits subproductions
can discard already processed bits.

## Full witnesses

[PeakCategory](../RCompress/Experiments/PeakCategory.lean)
uses count symbol 25 at width fifteen and the lowest value in its
24-bit band, 16,625. A comb-shaped count tree keeps symbol zero
available for later one-item blocks.
[PeakMap](../RCompress/Experiments/PeakMap.lean) selects RLE setting
16, uses width fifteen for tree zero and the other 255 literal map
indices (tags 17 through 271), and fills the leftover Kraft space
with widths one through seven. All 256 tree identifiers appear.
Both maps meet their bound without using a repeat or the final
move-to-front operation.

[PeakTables](../RCompress/Experiments/PeakTables.lean) and
[PeakCoding](../RCompress/Experiments/PeakCoding.lean)
concatenate these fields and the maximum-size books. The header
parser produces the specified coding state with every suffix
preserved. Literal, command and distance words use two active
one-bit leaves each. The body only needs the first leaf in each
book. Each category switches after 16,625 symbols, then advances
through another 255 types, one symbol per type.
[PeakSchedule](../RCompress/Experiments/PeakSchedule.lean)
establishes actual coverage of all types.

Every command inserts zero, then copies two bytes from distance one.
The [lookups](../RCompress/Experiments/PeakLookup.lean) and
[packet reads](../RCompress/Experiments/PeakReads.lean) work under
all the contexts reached. The 16,880 commands produce exactly
50,640 zeros and cost 53,700 body bits. See the
[body proof](../RCompress/Experiments/PeakBody.lean) and
[complete streams](../RCompress/Experiments/PeakStream.lean).

A second family uses one type per category and a one-byte output.
[TallBook](../RCompress/Experiments/TallBook.lean) and
[TallWire](../RCompress/Experiments/TallWire.lean) put the maximum
spelling on all three books. At post bits 3 and direct field 15
this compact stress case occupies 957 compressed bytes. It is
useful for exercising a large header without large output.

## Evidence and qualification

[CeilingStudy](../CeilingStudy.lean) independently enumerates
regular auxiliary transmissions using rows of mass, consumed bits
and multiplicity. A row stops on reaching mass 32. Including
distinct skips 0, 2 and 3, the count is 28,105,529,494. This
equals the sum of the earlier verified assignment counts by skip.
Exactly 442 charge 70 field bits and none exceed 70. The one-byte
family passed 192 split decodes across all 64 distance settings.

[PeakHeaders.csv](Data/PeakHeaders.csv) records the maximum and
boundary runs. The full decoder accepted both extended controls.
The narrow decoder accepted K = 544, and rejected K = 545 and
K = 1,056. As well as the declared bytes, the experiment checks
the one-bit-short header, preservation of an arbitrary two-bit
sentinel, the one-byte-short output cap, truncation and resumption
across a cut halfway through the input.

[Brotli CLI 1.2.0 observations](Data/PeakCLI.csv) agree with the
narrow decoder on this family. All 64 one-byte streams and the
ordinary maximum decoded correctly. The CLI accepted K = 544
and rejected K = 545 and K = 1,056. The extended examples all use
WBITS 25, identical command bodies and identical actual output.
The high active distance symbol is unused. Changing K alters that
second leaf and its width description in each distance tree.
This evidence does not identify the CLI's internal implementation
or change the modeled [RFC 9841 large-window rules](https://www.rfc-editor.org/rfc/rfc9841.html#section-6).

## Replay

```bash
set -euo pipefail
export LC_ALL=C
lake build CeilingStudy
e=.lake/build/bin/CeilingStudy
$e --oracle
$e --parse | cmp - Research/Data/PeakHeaders.csv
$e --vectors .lake/peaks
{
  echo 'vector,brotli120'
  for f in .lake/peaks/*.br
  do
    if brotli -dc "$f" > .lake/peak-decoded 2> .lake/peak-message
    then
      cmp .lake/peak-decoded "${f%.br}.bin"
      echo "$(basename "$f"),equal"
    else
      test ! -s .lake/peak-decoded
      grep -q 'corrupt input' .lake/peak-message
      echo "$(basename "$f"),rejected"
    fi
  done
} | cmp - Research/Data/PeakCLI.csv
```
