# Verified corrections and interpretation tests

The [source manifest](Data/Standards.tsv) records all seven RFC
texts and the [RFC Editor register](https://www.rfc-editor.org/errata.json)
as retrieved on 2026-12-13. [The scoped index](Data/Errata.tsv)
contains 17 records. Five are verified. The other 12 have
independent dispositions. In particular a report or a proposed
future update does not silently amend a reference grammar.
There are no verified corrections for RFCs 1950, 1951, 9659 or
9841 in this snapshot. The [December 17 comparison](SourceReview.md)
confirmed these dispositions against a later register.

## Verified set

| RFC and record | Checked property |
|---|---|
| [1952 §2.3.1.1, 7517](https://www.rfc-editor.org/rfc/inline-errata/rfc1952.html) | `Gzip.Errata.eid7517` reads the identifier bytes 41 70 hex as Ap, preserving data and tail. `both` checks both Ap and AP. The uppercase variant is an unknown ID a reader can skip. |
| [7932 §3.5, 5948](https://www.rfc-editor.org/rfc/inline-errata/rfc7932.html) | Consecutive repetitions can number three or more. The chain derivation below gives actual grammar and stream witnesses. |
| [8878 Appendix A, 6441](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html) | `Zstd.Errata.eid6441` checks state zero for every successor value and arbitrary tail. The LL, ML and OF columns consume 4, 6 and 5 bits. A duplicate zero-bit entry fails these transitions. All 160 appendix cells were [already compared](FSE.md). |
| [8878 §3.1.1.5, 6442](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html) | `Zstd.Errata.eid6442` proves the unique nine-transition trace using offset value three for the zero-literal predecessor operation. The last cell requires separate treatment below. |
| [8878 §3.1.1.3.1.1, 7297](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html) | `Zstd.Literals.Lane.eid7297` checks both four-stream size fields have lower bound six. `firstImpossible` proves a smaller value forces failure before any continuation, for all three four-stream widths and both compressed kinds. |

### A surviving example inconsistency

The last two rows of Table 18 cannot simultaneously be correct
as printed, even with the verified penultimate correction. The
new history is (2221,2222,1111). A zero-literal value one swaps
the first two entries, preserving the third. The last row still
shows 3333. `lastCellConflict` rules out this trace and
`finalSlot` proves the invariant independently of the numbers.
Use the [transition prose](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.5)
for the final update. [Report 8085](https://www.rfc-editor.org/errata/eid8085)
documents the discrepancy. Its status is Reported. The chosen
semantics agree with the existing [repeat model](RepeatStates.md).

### Four-stream literal bounds

A corrected header is necessary but insufficient. With n output
literals set c = ⌈n/4⌉. The three leading lanes each produce c
bytes and the fourth n − 3c. Every Huffman symbol costs at least
one bit. Each reverse stream ends with a marker even if it
produces nothing. Including the six-byte jump table gives the
following payload floor before adding a fresh tree.

    6 + 3 (⌊c/8⌋ + 1) + ⌊(n − 3c)/8⌋ + 1

`Lane.parallel` proves this directly against the four-stream
relation. `headerCost` counts at least two bytes for a new
Huffman description. `dataCost` and `missingBytes` justify
rejecting a declared payload below its floor without decoding
it. There is no corresponding positive tree charge for reuse.
`shortestReuse` and `shortestFresh` reach the absolute floors
10 and 12 with six zeros and a binary tree. Here the fourth
stream contains just the marker. These lengths exclude the
literal header and sequence count. The runner checks all six
formats at every pair of sizes through 16, then 27 lengths
from 6 through 32 with fresh trees and reuse.

## A sharp joint bound from the Brotli correction

All names here belong to `Brotli.Run.Extreme`.
`Contains` locates a consecutive repeat chain starting with
no previous digit of the same tag. Its starting state must
result from the actual preceding operations. `chainLimit`
proves limits of five digits for tag 16 and four for tag 17,
when the explicit alphabet has at most 1,128 positions. This
covers [the nominal extended distance alphabet](BrotliHeaderLimit.md).

Can both maxima occur in one complete tree? `alphabetFloor`
requires at least 934 explicit positions.

1. The maximum representable repeat using four base-4 digits
   is 342. Five digits therefore require at least 343 copies.
   The three-digit base-8 maximum is 586, so four digits
   require at least 587 zeros. The [capacity argument](BrotliRuns.md)
   is independent of entropy prices.
2. The implicit initial width 8 cannot supply such a positive
   chain. Even 343 symbols of width 8 would exceed the Kraft
   budget. `anchorSource` proves a different anchor already
   occurred. Thus at least 344 positive positions have the
   same width w.
3. Remove the 587 zeros and the 344 equal widths by
   permutation. At depth 15 their charge is 344 × 2^(15−w).
   `noPair` checks the remaining slots cannot be filled by
   two or fewer widths, allowing zero as an unused position.
   This yields 587 + 344 + 3 = 934.

The construction emits a 9, then 587 zeros, then 343 more
nines, then 2, 4, 6. The two chains have all-zero extra digits.
A zero run preserves the nonzero anchor. The Kraft units are
22,016 + 8,192 + 2,048 + 512. `both`, `program`, `good`
and `sharpBoth` prove the expansion and accepted prefix for
every nominal alphabet of size at least 934. The specific
distance tree fits the full extended active cap. `valid`
places it in a 26-byte stream decoding to a single zero byte.
This construction tests the transmission and validation of
a tree even when no distance symbol is consumed.

Two independent ordinary command-tree controls have 422 and
677 positions. They exercise the longest 16 and 17 chains
respectively. `Controls.stream` proves both outputs. For
testing, compare the complete wires before and after any
specialization of the repetition logic. Splitting a chain at
a packet boundary must preserve the accumulated count.

## The HTTP window

[RFC 9659 §§3 and 5.1](https://www.rfc-editor.org/rfc/rfc9659.html#section-3)
applies a window limit to the zstd content coding. The model
uses 8,388,608 bytes, consistent with the binary units in the
[RFC 8878 descriptor formula](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.2).
`Zstd.HTTP.gate_iff` derives the exact branch. A window byte
through 104 is acceptable. For single-segment frames test the
raw content size directly. The 256-byte bias on the two-byte
form cannot cross this threshold. All other header validation
is still required. The optimization needs no power or product
for this gate. It does not replace the actual window calculation
used for history.

`HTTP.packets` equates the restricted reader to a wider one
together with the condition on every standard frame, keeping
the same dictionary and offset policy. Skips add no constraint.
The 256 empty-frame probes pass for every window byte when
the general cap is 2^42 bytes. Exactly 105 pass under HTTP.
This is a property of compressed data, independent of
content negotiation.

## Reproduction and limits

```bash
set -euo pipefail
lake build Pipe ErrataStudy
lake exe ErrataStudy --oracle
lake exe ErrataStudy --vectors .research-cache/errata-trials | cmp - Research/Data/ErrataVectors.csv
set -euo pipefail
export LC_ALL=C
r=.research-cache/errata-trials
{
 echo 'name,result'
 for f in "$r"/*.gz "$r"/*.br "$r"/*.zst
 do
   base=${f%.*}
   case "$f" in
     *.br) check=(brotli -dc) ;;
     *.zst) check=(zstd -q -dc --long=24) ;;
     *.gz) check=(gzip -dc) ;;
   esac
   if "${check[@]}" "$f" > "$r/recovered" 2> "$f.log"
   then
     cmp "$r/recovered" "$base.bin"
     echo "${base##*/},equal"
   else
     test ! -s "$r/recovered"
     echo "${base##*/},rejected"
   fi
 done
} | cmp - Research/Data/ErrataCLI.csv
```

[Wire lengths](Data/ErrataVectors.csv) and [external results](Data/ErrataCLI.csv)
are separate. GNU gzip 1.14, Zstandard 1.5.7 with a wider
window allowance, and Brotli 1.2.0 recovered 23 of 24 vectors.
The combined large-window witness was rejected. Both ordinary
repetition controls passed. The result is consistent with the
[distance-profile distinction](BrotliCutoff.md), without
identifying the CLI's internal reason. Test the narrower profile
separately. Do not switch profiles after a failure.

To refresh the evidence, fetch each text from
`https://www.rfc-editor.org/rfc/` and the current registry,
then compare digests against the manifest and re-evaluate
changed records individually. The extracts in this directory
are metadata and independent tests. The remaining status and
profile choices are tracked in the [standards ledger](Standards.md).
