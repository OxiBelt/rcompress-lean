# Recovering a window-change certificate from Brotli bytes

[ReadTrace](../RCompress/Formats/Brotli/ReadTrace.lean)
parses a meta-block with the existing header grammar, checks
its output budget and records the first alignment within it.
Coded blocks use the [observing interpreter](BrotliCommandTrace.md).
[ReadSequence](../RCompress/Formats/Brotli/ReadSequence.lean)
combines the first alignment and numeric peak, stopping at
the first final meta-block. Dropping the observations recovers
the reference reader, including the exact suffix. The
[window image](../RCompress/Formats/Brotli/WindowImage.lean)
theorem recovers the unique original bit spelling from any
successful window read.

[ProfileSource](../RCompress/Formats/Brotli/ProfileSource.lean)
combines the window, context, dictionary and block observations
with mandatory terminal zero fill. `Resize.exists_iff` proves
that a profile paired with the specified output exists exactly
for a valid stream within credit. `Resize.sound` certifies
every returned profile. The code keeps only the three fields
needed by the [transport proof](BrotliRephase.md) in the
profile, with a separate full decoded output. Its grammar is
the same as the baseline. The first cut is a count of body
bits, excluding WBITS and excluding the alignment zeros.

[MinWindow](../RCompress/Formats/Brotli/MinWindow.lean) exposes
an executable transformation from bytes to bytes.
`successful` proves exact admission and `preservation`
gives decoding under the same output limit and dictionary,
the smallest same-mode address-preserving exponent, and
the output length. No search over dictionary byte collisions
is attempted. The proof preserves the large-window grammar
flag. In particular minimizing an extended source to ten
bits does not recode it into an ordinary Brotli stream.

## Costs

One measured decode plus prefix transport. Earliest alignment
can be at the very end. The reference still unpacks the
complete input, retains history and traverses remaining list
lengths at meta-block boundaries. The observation is inexpensive
in scalar state but does not cure those baseline costs.
The prototype's list result materializes even a suffix that a
range-based consumer could share.

## Reproduction and interpretation

Run `lake exe BScanStudy .lake/rephased` for
[14 constructed vectors](Data/BScan.csv). The harness compares
every proper byte prefix with the decoder, rejects one-byte-short
credit for nonempty output and reopens the rewritten stream.
The examples include empty and raw inputs, metadata interleaved
with a compressed copy, and extended exponents up to 62.

Regenerate the [44 corpus results](Data/BScanCorpus.csv)
with the [existing fixtures](Corpus.md).

```bash
set -eo pipefail
export LC_ALL=C
.lake/build/bin/BScanStudy .lake/resized .research-cache/corpus/*.bin
for f in .lake/{rephased,resized}/*.br
do
  brotli -dc < "$f" | cmp - "${f%.br}.bin"
done
```

All 58 targets matched Brotli CLI 1.2.0 and Lean. On the
external frames every original used WBITS 24. All 44 allowed
smaller exponents. The sum of declared window sizes went from
738,196,800 to 10,988,864 bytes. A growing history retaining
only the smaller of output length and window would instead
go from 11,243,136 to 9,839,926 bytes summed across the 44
final states. Only five files reduce that latter measure.
Neither sum is measured process memory or a concurrent peak.

Minimum windows lengthened ten frames and shortened two.
Total wire size changed from 2,536,880 to 2,536,888 bytes.
The replacement prefixes sum to 303,461 bytes. The preserved
suffixes sum to 2,233,427. Twenty frames rewrote only the
first byte. A smaller exponent is not uniformly cheaper, even
in encoded bytes. The next decision should include whether
rewriting the prefix is worth its cost at all.
