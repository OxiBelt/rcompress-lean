# Exact cutoffs for large-window distance alphabets

[Shared Brotli §6](https://www.rfc-editor.org/rfc/rfc9841.html#section-6)
extends both the window field and the maximum number of distance
extra bits. Validation applies even to an active symbol that no
command actually uses. The relevant value is the largest distance
the symbol **could** represent. The default profile tests against
2^63−4. The optional narrower policy also limits WBITS to 30 and
checks maximum distances against 2^31−4. The model uses natural
numbers in both paths.

## Derivation

Write P for NPOSTFIX, S = 2^P, D for NDIRECT, G = 16+D and A for
the transmitted alphabet size. D is the four-bit direct field times S.
For a symbol i ≥ G let y = floor((i−G)/S) and r = (i−G) mod S.
Set b = floor(y/2)+1. After setting all b extra bits, its largest
distance is

```text
((3 + y mod 2) × 2^b − 5) × S + r + D + 1.
```

This follows from the [base distance grammar](https://www.rfc-editor.org/rfc/rfc7932.html#section-4).
For a cap of 2^B−4 let q = B−P−2. The weight before scaling is at
most 3×2^q for y < 2q−1, exactly 4×2^q at y = 2q−1, and at least
6×2^q above it. With P ≤ 3, D ≤ 120 and B ≥ 13 the outer cases
are settled independently of r. At the boundary, legality reduces
to D+r+5 ≤ 5S. Consequently the permitted symbols form one prefix
whose exclusive end is

```text
min(A, G + (2q−1) × S + min(S, max(0, 5S−D−4))).
```

For an ordinary stream the cutoff remains A. The
[band proof](../RCompress/Cost/TailBand.lean) and
[arithmetic translation](../RCompress/Formats/Brotli/DistanceCutoff.lean)
establish equivalence for **all** indices, including symbols below G
and out-of-range indices. Computing this endpoint avoids building
the large powers or evaluating overflowing intermediate distances
in a fixed-width implementation. Subtract D+4 with saturation.
Do not subtract unsigned values first and then clamp a wrapped result.

## Fuse the cutoff with parsing

* Simple codes use the bit width of A. Check the at most four decoded
  identifiers against the cutoff before constructing the book.
  [BoundSimple](../RCompress/Spec/BoundSimple.lean) proves exact
  equivalence. At A = 1,128 and cutoff 544, decoding identifier zero
  with the smaller alphabet leaves one spurious bit for the next
  field. [The counterexample](../RCompress/Cost/CutoffWork.lean)
  works with arbitrary following bits.
* A successful complex description ends at its last positive width.
  [WidthStop](../RCompress/Spec/WidthStop.lean) and
  [BoundComplex](../RCompress/Formats/Brotli/BoundComplex.lean)
  prove that limiting expansion to the cutoff is precisely equivalent
  to bounding all active indices. Shortening the expansion budget
  cannot change a valid spelling or its remainder. This includes the
  [singleton shortcut](BrotliCollapse.md).
* [BoundBooks](../RCompress/Formats/Brotli/BoundBooks.lean) extends
  the result to lists of distance trees. [BoundCoding](../RCompress/Formats/Brotli/BoundCoding.lean)
  proves equality of the complete coding-header grammars including
  failures. A Lean compiler rewrite uses the fused reader. Both the
  whole-stream and resumable builds referenced the replacement.
  Other parts of the decoder can still reject invalid commands.

At the largest advertised alphabet the bounds are 1,056 full and
544 narrow. For 256 valid distance books the original large-window
validation pass visits 288,768 indices. The fused path calculates
one cutoff, constrains the existing expansion check, and performs
at most 1,024 identifier comparisons if all books are simple.
This counts the removed post-check and its replacement only.
Building the books, decoding extra bits and materializing data
remain separate work. Neither byte storage nor CPU time follows
from this index count.

## Independent profile semantics

[NarrowCoding](../RCompress/Spec/NarrowCoding.lean) defines safety
of each active symbol by the original maximum-distance expression.
[NarrowRead](../RCompress/Formats/Brotli/NarrowRead.lean) characterizes
the narrowed header and window transitions. [ProfileSteps](../RCompress/Spec/ProfileSteps.lean)
allows a profile to restrict existing transitions. Each permitted
transition has identical input consumption, output and resource
accounting. The restricted evaluator terminates by the same
lexicographic descent as the [unrestricted machine](BrotliResume.md).
[ProfileFeed](../RCompress/Formats/Brotli/ProfileFeed.lean) proves
exact agreement with permitted finite paths, packet invariance
and preservation of the full decoder's output. The scalar profile
driver retains a full output history and the current unparsed suffix.

[NarrowProfile](../RCompress/Formats/Brotli/NarrowProfile.lean)
proves equality for ordinary Brotli. The experimental classifier
distinguishes success under both policies, success only under the
full policy, and unresolved failure under the supplied budget.
It can retry with the full reader, so its classification work is
separate from a single-policy decode. A refusal by this classifier
does not establish malformed input.

## Two exact witnesses

Both fixtures insert the single byte 0x41. The final command
exhausts MLEN before any distance is consumed.

* [A 1,024-symbol alphabet](../RCompress/Experiments/CutoffPeak.lean)
  is attainable at P = 3, D = 120, WBITS = 30. Its complete stream
  is `11 5e 00 00 e0 87 08 0a 44 06 00 40 00 00` in hexadecimal.
  Lean proves the full stream judgment and the classifier's full-only
  result for any supplied context tables and dictionaries. With
  P = 3 the direct field must be at least 11 for such a flat alphabet
  to fit the full cutoff. The same threshold applies to 512 active
  symbols under the narrow cutoff.
* [The last partial group](../RCompress/Experiments/DistanceFringe.lean)
  occurs at P = 3, D = 32. The exclusive cutoff is 460 for B = 31
  and 972 for B = 63. The eleven bytes
  `11 5e 00 00 60 82 08 0a 44 62 39` select a simple alphabet with
  active symbol 459. The kernel verifies that the narrow decoder
  emits 0x41. That symbol's maximum distance is exactly 2,147,483,644.
  Symbol 460 would exceed the limit by one.

## Evidence and interpretation

[CutoffStudy](../CutoffStudy.lean) checks each symbol through
one beyond the last valid index, both policies, both window
forms and all 64 postfix and direct-field combinations. All 94,112
comparisons with the maximum-distance relation passed. It generates
[800 full vectors](Data/DistanceProfiles.csv), checks the fused and
post-checked distance readers, and runs the complete decoders.
The file keys use the direct **field** and one plus the highest
active symbol. The narrow evaluator passed all 10,620 one-cut packet
splits and the zero-budget controls. All 44 standard whole members
from the [corpus protocol](Corpus.md) decoded correctly through
each of the full, packetized and narrow paths.

| Profile | Flat accepts out of 340 | Simple accepts out of 460 | Total |
|---|---:|---:|---:|
| Full | 226 | 324 | 550 |
| Narrow | 150 | 167 | 317 |

The initial sweep had 748 vectors. Brotli CLI 1.2.0 disagreed with
the narrow policy on symbol 459. Adding 52 nearby points isolated
the difference. The [external readback](Data/DistanceCLI.csv) has
305 successful exact-byte outputs. There are 233 full-only successes
and 12 stream rejections that the exact narrow policy would accept.
All twelve involve symbols 456 through 459 at P = 3, D = 32 with
WBITS 10, 24 or 30. The CLI accepted 455 at these settings.
No rejected full-profile vector was accepted by the CLI.

Rounding the cutoff down to whole groups of S agrees with every
CLI observation. [WholeBands](../RCompress/Cost/WholeBands.lean)
proves that this conservative restriction is sound as a subset and
that precisely one parameter pair loses four symbols at either
word size. Agreement is an empirical compatibility hypothesis.
It does not identify the CLI's internal decision procedure or
change the RFC profile. The default implementation preserves
partial groups.

## Replay

```bash
set -euo pipefail
lake build CutoffStudy Vectors
exe=.lake/build/bin/CutoffStudy
$exe --oracle
dir=.lake/distance-test
$exe --vectors "$dir" | cmp - Research/Data/DistanceProfiles.csv
$exe --classify "$dir/p3-d15-w30-flat-1024.br" 1
$exe --classify "$dir/p3-d4-w30-simple-460.br" 1
.lake/build/bin/Vectors unbr-large 1 < "$dir/p3-d15-w30-flat-1024.br"
.lake/build/bin/Vectors unbr-narrow 1 < "$dir/p3-d4-w30-simple-460.br"
printf A > "$dir/expected"
{
  echo 'vector,cli'
  tail -n+2 Research/Data/DistanceProfiles.csv | cut -d, -f1 | while read -r key
  do
    if brotli -dc "$dir/$key.br" > "$dir/decoded" 2> "$dir/messages"; then
      cmp "$dir/expected" "$dir/decoded"
      echo "$key,true"
    else
      test ! -s "$dir/decoded"
      grep -q 'corrupt input' "$dir/messages"
      echo "$key,false"
    fi
  done
} > "$dir/results.csv"
$exe --compare "$dir/results.csv"
cmp "$dir/results.csv" Research/Data/DistanceCLI.csv
```

The last comparison is specific to the observed reference build.
Preserve any new observations separately with their version and
profile. In a future port keep the two size parameters explicit in
the simple reader. Use the exact cutoff for the full format and
test both witness files before optimizing the active-distance check.
