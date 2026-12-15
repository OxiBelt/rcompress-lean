# Thirty bits for a single width on encodable DEFLATE books

The earlier [packing bound](DeflateStatisticPacking.md)
allows thirty bits for a positive-width price function.
Its abstract capacity alone cannot show that twenty-nine
bits fail on transmitted alphabets. Resolve that question
for width nine with a family of actual headers.

## Build the witnesses

[DTilesModel](../RCompress/Formats/Deflate/DTilesModel.lean)
chooses nonnegative q, a through e, v and a residue r in
{0,1,2}. Let S = a+b+c+d+e. The target bank has fixed
coefficient 3q+r+S and full coefficient a+b+v. These
coordinates retain q and r by division by three. Use
S ≥ 11 and the budget

    4q + 9a + 10b + 5c + 6d + 7e + 6v + overhead(r) ≤ 308
    overhead(0) = 0, overhead(1) = 2, overhead(2) = 3.

The construction lays out width-nine runs and separators
across 286 literal/length and 30 distance positions.
A run crossing the boundary must be treated as one.
[DFillModel](../RCompress/Formats/Deflate/DFillModel.lean)
fills the remaining Kraft mass with other depths. At
depth nine there are 512 units. The binary expansion of
the deficit supplies the spare leaves. An odd unit can be
represented by two depth-ten leaves to avoid introducing
a new nine. The filling proof handles both alphabets
and an active end-of-block symbol. The resulting header,
body and gzip member have round-trip proofs.

## Separate counting from execution

[PricePopulation](../RCompress/Formats/Deflate/PricePopulation.lean)
numbers a larger parameter domain using weighted budgets
308, 306 and 305 for r = 0, 1 and 2 respectively. It
has 560,294,255 elements. A conservative numbering of
the tuples excluded by S < 11 needs at most 18,504,486
values. A candidate representation with k states for
physical width-nine functions would give an injection
of the larger family into k + 18,504,486 states. Thus

    k ≥ 541,789,769 > 2^29.

Each physical input must have valid counts and a header
witness. Equal stored values must imply equal optional
group costs for all prices. The theorem `Nines.bits`
proves feasibility at fixed width n exactly when n ≥ 30.
This result does not count the entire set of reachable
banks, establish the minimum for each other width or
justify multiplying the single-width minimum by fifteen.

## Reproduction and transfer

[DCountStudy](../DCountStudy.lean) tightens the count by
enumerating the excluded small coordinates and checking
the remaining weighted combinations. Its 548,503,644
retained tuples are an executable result. The theorem
uses the smaller lower bound above. [DTilesStudy](../DTilesStudy.lean)
checks 2,763 layouts. [DFillStudy](../DFillStudy.lean)
checks the complete books and emits 56 gzip fixtures.
The [layout](Data/DTiles.csv), [wire](Data/DFill.csv) and
[count](Data/DCount.csv) tables can be recreated with

```bash
set -eo pipefail
lake exe DTilesStudy | cmp - Research/Data/DTiles.csv
lake exe DFillStudy .lake/dfill | cmp - Research/Data/DFill.csv
lake exe DCountStudy | cmp - Research/Data/DCount.csv
for f in .lake/dfill/*.gz; do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
  pigz -dc < "$f" | cmp - "${f%.gz}.bin"
done
```

For a self-contained fixed-size cache of this single response,
thirty bits already attain the information bound. A smaller
record would have to change the domain, use auxiliary context
or permit conflicts resolved elsewhere. Ranking calls, table
storage and interleaving with other widths still require their
own tradeoff analysis.
