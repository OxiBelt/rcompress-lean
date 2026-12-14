# The cost of keeping an unused leaf

## Result

Take a nonnegative integer histogram w with at least
two positive entries and a positive length cap b with
room for every observed symbol. Let f be any lower
bound on the positive counts. A feasible code assigning
a positive width to a zero-count symbol costs **at
least f more bits** than a length-limited optimum.
An index beyond the end of the histogram counts as
zero. The code can be incomplete and need not use the
same total number of symbol positions.

The price is the sum of frequency times width over
observed symbols. This is a payload statement. The
[unused-leaf example for Brotli](BrotliHoles.md)
concerns serialized description bits as well. Those
can favor an apparently wasted codeword.

## Proof

[UnusedMass](../RCompress/Prefix/UnusedMass.lean)
projects the candidate to positive histogram positions.
The weighted price is unchanged. Removing even one
positive width at an unobserved index leaves strictly
less than the capacity 2^b. The argument includes
implicit trailing zeros in the histogram.

Let d be the largest observed width. Every used slot
count is divisible by 2^(b−d). So is total capacity.
The remaining capacity must accommodate shortening
one deepest observed code by one. With at least two
observed symbols the shortened code remains positive.
The saving is at least f. [SupportDrop](../RCompress/Prefix/SupportDrop.lean)
uses this construction and compares it with
[package-merge](PackageMerge.md). The result uses the
earlier [saturation argument](../RCompress/Prefix/Saturation.lean)
with a quantitative lower bound on the improvement.
[StrictSupport](../RCompress/Prefix/StrictSupport.lean)
specializes to f = 1 and proves that **every** minimizing
tree has exactly the observed support.

## Sharpness and exceptions

[SupportTies](../RCompress/Experiments/SupportTies.lean)
proves equality for every positive f. Use two symbols
of frequency f, depth cap two, and a third unused
position. Widths 1, 2, 2 cost 3f bits. The optimum costs
2f. With a single observed position and the convention
that every active code needs at least one bit, widths
1, 1 tie the singleton. A zero-bit singleton would
require a different model.

## Experiment and application

`lake exe DSlackStudy` enumerates positive histograms
with frequencies one through three, up to five observed
symbols and all feasible positive width vectors with
one spare leaf at depth caps one through four.
Check a leading zero frequency and an implicit trailing
zero on each pair. In the [table](Data/DSlack.csv)
461,430 comparisons with at least two observed symbols
gave 4,220 equalities at the lower bound, 1,156 with
minimum frequency above one. No candidate tied the
optimum there. Singleton histograms yielded 60 ties
in 180 comparisons.

For a fixed histogram, mark spare leaves when building
the support. One pass over bins and code lengths suffices
to apply the lower bound given the optimum and the
minimum positive frequency. It avoids training a trial
with a support superset in payload-only searches. Do
not exclude such trials from a whole-wire optimizer
unless the possible header saving is bounded separately.
