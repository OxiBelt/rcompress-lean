# Complete dynamic headers with arithmetic width prices

## Proof path

Use [the bounded solver](DeflateRunArithmetic.md) on
each maximal run, retaining the predecessor reset only
at actual changes. Never force a reset at the boundary
of the two data alphabets. [BatchQuote](../RCompress/Algorithms/BatchQuote.lean)
combines the local plans. [BatchPrice](../RCompress/Cost/BatchPrice.lean)
provides the price-only pass and proves equality to the
original bit-level dynamic program including failure.

[BatchHeader](../RCompress/Formats/Deflate/BatchHeader.lean)
applies the valid count, prefix and completeness checks
before the pass. For any supplied fields the estimated
length matches that of the older verified proposal, and
the selected new header has both the claimed length and
the original grammar. The arithmetic proof applies to
both completeness profiles for a fixed field vector.

[ArithmeticWriter](../RCompress/Formats/Deflate/ArithmeticWriter.lean)
optimizes the same three complete code-length alphabets
as [the earlier menu](Dynamic.md). Rank numeric prices
first. Construct commands and their codewords only for
the winning fields. The encoder has an ordinary DEFLATE
stream proof and produces exactly the same number of
bytes as the earlier trained writer for each valid parse.
The result excludes varying the data books or choosing
a new parse. The [joint optimizer](JointHeader.md)
has a wider choice of headers.

## A worst case from many short runs

Per positive run there is one formula row. Per zero
run there are at most six, plus a possible all-long
alternative. A length-one zero run cannot have that
last alternative. Let Q count all row attempts and any
direct long proposal, **before** validating their counts.
For an input vector of length N, [BatchBounds](../RCompress/Cost/BatchBounds.lean)
bounds Q by N + 5 ceil(N/2). Charge the base N against
run lengths, then at most five more per maximal zero
run. The zero runs are separated by at least one width.

[BatchPeak](../RCompress/Experiments/BatchPeak.lean)
achieves Q = 1,113 at N = 318 using alternating live
and zero widths. The literal book has 113 widths of
seven and 30 of eight. The distance book has 16 widths
of four and transmits 32 positions. The end marker is
live. A valid complete code-length alphabet activates
17 but omits 16. Many rows are structurally impossible.
This is a header-level witness under the model. Readers
that reject 32 declared distance widths have a separate
interoperability restriction.

## Reproduction and boundaries

[Five synthetic cases](Data/DZFull.csv) and
[eleven corpus cases](Data/DZFullCorpus.csv) passed
complete Lean gzip decoding. GNU gzip and pigz reproduced
the corresponding originals. Four corpus headers and
all five synthetic headers differed in bits. The eleven
corpus inputs gave 706,786 raw compressed bytes in both
writers. Across the three code-length trees per input,
the corpus produced 231,696 DP command trials versus
5,553 arithmetic row attempts. A row computes several
natural-number products, bounds and divisions. These
are different operations. Both exclude the separate
winning replay, table construction and output work.

Prepare [the corpus](DynamicBooks.md) and run

```bash
set -eo pipefail
export LC_ALL=C
lake build DZFullStudy
lake exe DZFullStudy .lake/dzfull | cmp - Research/Data/DZFull.csv
.lake/build/bin/DZFullStudy .lake/dzfull .research-cache/corpus/*.bin | cmp - Research/Data/DZFullCorpus.csv
for f in .lake/dzfull/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}"
  pigz -dc < "$f" | cmp - "${f%.gz}"
done
```

A port can cache the runs once and evaluate every tree
without materializing candidate command vectors. The
price pass needs a running sum and a way to represent
infeasibility. Retain the winner or replay its counts.
When bit identity matters the tie policy needs its own
contract. The DP's old choice among tied counts is not
part of this size guarantee.
