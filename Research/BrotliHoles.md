# When an unused main symbol is necessary

The [small-alphabet oracle](BrotliTraining.md) identified a family
of losses where every depth-restricted payload trainer omitted the
same symbol. Would the effect survive on a literal alphabet of
size 256, where unused symbols above the observed range can also
be assigned? This study proves a positive answer for one input,
then tests a bounded search guided by the example.

## A sharp byte-alphabet counterexample

The source is the six bytes `01 02 03 04 05 05`. Use a single
compressed final insertion with the same command and distance
headers in every row. All trailing positions in each array below
are inactive. The proof compares against **every** accepted
[RFC 7932 prefix description](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.2)
covering the events, including those activating any subset of the
250 higher symbols.

| Main widths at indices 0 to 5 | Header bits | Data bits | Combined | Packed bytes |
|---|---:|---:|---:|---:|
| 0, 3, 3, 2, 2, 2 | 25 | 14 | 39 | 13 |
| 0, 3, 3, 3, 3, 1 | 24 | 14 | **38** | **13** |
| 3, 2, 3, 3, 3, 2 | 18 | 15 | **33** | **12** |

[HoleWitness](../RCompress/Experiments/HoleWitness.lean) certifies
each bit string and its costs. Its theorems establish the following.

* The minimum payload alone is 14. The first two rows tie on this
  metric. Choosing smaller total code lengths on a tie can still
  lose a header bit.
* Among all books omitting symbol zero, the minimum combined price
  is 38 bits. The second row attains it.
* Without that restriction the minimum is 33. Every optimum has
  zero active, even though no zero occurs in the data.
* With T combined bits the packed size is floor((66+T)/8).
  Omitting zero therefore forces at least 13 bytes. The last row
  needs 12. The [stored control](BrotliFlat.md) still needs only
  ten bytes. The result is about this insertion structure, with a
  genuine byte-alphabet header.

### Proof sketch

For positive main width w write m(w) = 2^(15−w), and m(0) = 0.
The inequalities 4,096w+m(w) ≥ 16,384 and
8,192w+m(w) ≥ 24,576 hold for every positive w. Apply the former
at symbols one through four and the latter at five. Their combined
Kraft mass is at most 32,768. This proves the 14-bit floor.
If zero is active the mass inequality is strict, so integral
payload cost is at least 15. Also at least one of these five
widths must reach three. [HoleBill](../RCompress/Cost/HoleBill.lean)
formalizes these supporting inequalities without assuming a trained
assignment.

Five distinct necessary symbols rule out simple grammar. A singleton
auxiliary code costs at least 32 header bits. For a regular auxiliary
code let m be the number of transmitted fields and F their bit count.
Each field obeys mass + 8 ≤ 6 × field length, hence
32+8m ≤ 6F. In addition F ≥ 8. The
[distinct-symbol premium](../RCompress/Cost/SymbolPremium.lean)
gives a second inequality. For a script of k commands using a set
U of distinct symbols, auxiliary fields plus script cost at least

```text
2m + k + 2|U| + sum of extra-bit widths on U.
```

Each used symbol pays for its own auxiliary field and at least one
command. This inequality retains the link between those costs.
If tag 16 occurs it is ninth in transmission order. At least two
commands are necessary. Without 16, at least five commands must
produce the five positive positions. Tag 17 is seventh in order.
A shallow main width (one or two) must occur literally before it
can be repeated. It forces HSKIP zero. The
[repeat cases](../RCompress/Cost/HoleBound.lean) use those facts
to bound the combined price, even when no data byte is encoded by
an explicitly assigned unused symbol.

For [direct-only scripts](../RCompress/Cost/HoleDirect.lean) omitting
byte zero requires transmitting width zero. In the presence of a
shallow width this forces at least five auxiliary fields. Zero,
the shallow width and a width of at least three are distinct.
At least six direct commands are needed. The premium inequality
then gives 24 header bits including mode, enough with the payload
floor of 14. With no shallow width, filling the Kraft sum requires
at least eight main positions and the payload alone costs at least
18. The proof handles the two-field auxiliary exception separately.
[HoleProof](../RCompress/Cost/HoleProof.lean) inverts the parser
and combines all cases. The lemmas in [HoleRuns](../RCompress/Spec/HoleRuns.lean),
[HoleEarly](../RCompress/Spec/HoleEarly.lean) and [HoleBudget](../RCompress/Cost/HoleBudget.lean)
justify the command counts and field locations.

## Forced leaves and threshold search

A support mask specifies mandatory leaves. Gather histogram entries
in index order for the mask, including any zero weights. Train a
complete tree with all of those indices active, then reinsert zeros
at excluded positions. [ForcedLeaves](../RCompress/Prefix/ForcedLeaves.lean)
proves that actual event costs are preserved under both projections
and that the resulting payload is minimal among feasible trees
covering the required support at the given depth cap. No smoothing
or fictitious samples are needed.

Scan positions in symbol order. Record for each observed symbol the
length of the zero-frequency gap immediately before it, including
a possible leading gap. Trailing zeros have no recorded successor.
At threshold t require all positions in every gap of length at most
t. [SupportGaps](../RCompress/Prefix/SupportGaps.lean) proves the
size and coverage laws. [GapModel](../RCompress/Spec/GapModel.lean)
shows that threshold zero gives exactly the sparse trainer.
[GapThreshold](../RCompress/Cost/GapThreshold.lean) reduces the
infinite set of thresholds to zero and the distinct positive
gap lengths. If there are k distinct positive gaps in n positions,
their lengths sum to at least k(k+1)/2. Each needs a terminating
observed position. Consequently k(k+3) ≤ 2n. At n = 256 this gives
k ≤ 21, attained by gaps 1,2,…,21 followed by four unused positions.

[GapBank](../RCompress/Algorithms/GapBank.lean) tries all feasible
depth caps for each mask. Its budget limits the number of positive
thresholds tried, in increasing order. Twenty-one gives full
coverage of this family for bytes. At most 15(budget+1) main width
arrays survive before header selection. [Retained](../RCompress/Cost/Retained.lean)
proves provenance of winners, so increasing this budget cannot
increase the best price. [SupportSearch](../RCompress/Algorithms/SupportSearch.lean)
proves round trips and dominance over the prior adaptive insertion
writer, which also considers flat and stored forms. On a constant
source the pre-existing singleton optimum is used directly.

No theorem says that threshold masks span every useful support or
that the selected trained assignments exhaust all shapes on those
masks. A mixture of filled and unfilled gaps of equal length is
one exclusion. Equal-payload alternative assignments are another.

## Evidence

[SupportStudy](../SupportStudy.lean) recovered **all 1,215** previous
misses on the same [5,456 histograms](Data/SupportOracle.csv).
The oracle includes all feasible width assignments. This finite
agreement is separate from the universal bit bound on the one
specific byte example.

[The per-workload table](Data/Support.csv) uses the same inputs as
[the training study](BrotliTraining.md). A budget row records the
cumulative number of trained trees, number of distinct width arrays,
number of header searches passing the incumbent cutoff, extra leaves
in the winning array, actual wire costs and two frontier indicators.
For each source and segment, the bit frontier retains the first row
and strict record lows on combined header and data bits. The byte
frontier uses the minimum after flat and stored fallback. Both
compare against cumulative training count, which increases with
every positive threshold tested. The leading row is the original
depth family. The complete table retains later equal-price rows
for diagnosing computational losses.

| Population | Strict bit wins | Saved bits | Byte wins | Saved bytes | Headers priced before | Headers priced after |
|---|---:|---:|---:|---:|---:|---:|
| Whole files | 1/11 | 5 | 0/11 | 0 | 40 | 217 |
| First 64 bytes | 5/11 | 52 | 4/11 | 5 | 18 | 524 |
| First 256 bytes | 2/11 | 35 | 2/11 | 4 | 29 | 615 |
| First 1,024 bytes | 3/11 | 41 | 3/11 | 6 | 35 | 512 |
| 16,384-byte chunks | 24/178 | 184 | 15/178 | 23 | 659 | 5,596 |

The largest reduction was 25 bits on the first 256 bytes of sum.bin.
The second positive threshold added 17 unobserved leaves. The header
fell from 273 to 200 bits while the payload rose from 654 to 702.
The adaptive result fell from 124 to 121 bytes. The first three
positive thresholds yielded 25, 15 and 3 record bit improvements
respectively. Later thresholds yielded none here. The first 64 bytes
of xargs.1 are a counterexample to always stopping after the second.
The additional search was expensive in this work model. Large
inputs gave no whole-file byte gain. Retain the budget as an
explicit workload choice.

## Reproduction and handoff

```bash
set -euo pipefail
export LC_ALL=C
lake build SupportStudy Vectors
exe=.lake/build/bin/SupportStudy
v=.lake/build/bin/Vectors
$exe --oracle | cmp - Research/Data/SupportOracle.csv
$exe --vectors .lake/support-vectors
for f in .lake/support-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/support-part.csv
    if [ "$first" = yes ]; then head -1 .lake/support-part.csv; first=no; fi
    tail -n+2 .lake/support-part.csv
    $v br-gaps 21 < "$f" > .lake/data.br
    brotli -dc .lake/data.br | cmp - "$f"
    $v unbr 1100000 < .lake/data.br | cmp - "$f"
  done
} | cmp - Research/Data/Support.csv
```

Prepare inputs by the [corpus protocol](Corpus.md). All 15 synthetic
fixtures and 11 full files passed Lean and Brotli CLI 1.2.0 checks.
The 11 files totaled 1,313,119 bytes, equal to the depth sweep.
The fixtures include both extrema for the six-byte example, the
sharp threshold count and the stored control.

For an independent implementation, scan zero counts once and bucket
gaps by length. The Lean model filters up to n possible lengths
against the recorded list. A presence bitmap and a single ordered
walk can replace that quadratic discovery step. Change support
monotonically. Reuse the original counts, and retain their zeros in
the active trainer. Apply the proved payload bound before a header
search. Equal minimum costs can have different wire encodings.
Check exact decoding and price before using a different tie order.
