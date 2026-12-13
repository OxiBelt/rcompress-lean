# A lower bound for Brotli header search

The [support-extension study](BrotliHoles.md) produced large numbers
of plausible main alphabets. Determining the exact auxiliary
spelling for each one is expensive even with the
[shared schedule](BrotliFactors.md). This study asks a smaller
question for each challenger. Can any spelling improve the current
combined cost?

## Lagrangian relaxation

Keep the main width sequence fixed and remove its trailing zeros.
For each auxiliary depth d let K(d) be the slots consumed at depth
five, zero if absent and 2^(5−d) otherwise. The regular auxiliary
book must occupy exactly 32 slots. Let E(d) be the transmitted
field length above its two-bit floor. E(0) = 0. Prices below use
units of 1/32 bit.

For a nonnegative integer p, fix the two repeat depths a and b.
A direct symbol's grouped charge Q is the minimum cost of all
its width runs at depth d with the applicable repeat price, or
unavailable if they cannot be spelled. Recall that every run
stores the prior nonzero anchor. Lock each repeat symbol's own
field to its prescribed depth. Try these charges independently
per column, dropping the total occupancy constraint.

```text
column = min over d of 32 × (Q + E(d)) + p × K(d)
V(p)   = minimum over a,b of the sum of the 18 columns
```

An unavailable choice gets a finite sentinel with slope zero.
Any feasible competitor supplies a finite choice at every column.
A low sentinel could weaken the lower bound but cannot invalidate
that comparison. [DualCost](../RCompress/Cost/DualCost.lean)
proves the relaxation against the exact tariff sum, including
implicit fields. [DualSplit](../RCompress/Cost/DualSplit.lean)
separates the columns into the 16 nonzero-related positions and
the two affected by zero-repeat price. This takes six evaluations
of each side in place of a 36-pair cross product.

Every positive main width except eight must occur as a literal
before it can be copied. Determine the latest such mandatory
position and subtract the greatest permissible leading skip
consistent with the mandatory early fields. Let S be that lower
bound on the number of fields. It may underestimate the real span.
[DualOpen](../RCompress/Cost/DualOpen.lean) proves the direction
required for pruning. In particular, a zero field between mandatory
endpoints still costs bits.

For any feasible regular header its cost in bits is at least

```text
2 + 2S + ceil(max(0, V(p) − 32p) / 32).
```

Use the maximum of this price and the [universal floor](BrotliTraining.md).
A main support of at most four symbols might admit a simple header.
A flat book can use a zero-bit auxiliary word. Use only the universal
floor for these cases. [DualRegular](../RCompress/Cost/DualRegular.lean)
and [DualHeader](../RCompress/Cost/DualHeader.lean) establish the
inequality against arbitrary successful parses with the requested
main support and widths. The comparison excludes no valid auxiliary
fillers.

## Selecting a price

[PriceCurve](../RCompress/Algorithms/PriceCurve.lean) represents a
sum or minimum of affine functions without expanding the Cartesian
product. [CompileDual](../RCompress/Algorithms/CompileDual.lean)
partitions the runs by direct symbol, computes each charge once
and proves that the resulting expression evaluates to V(p). It
has 648 candidate leaves and twelve zero leaves for the bases of
the sums. One trial returns an affine line I + Jp attaining V
there and bounding V from above at **every** other price.

Consider the rightmost line, formed by always taking the final
option. Each of its 18 fields is either depth five or an unavailable
sentinel, so J ≤ 18. It follows that all prices greater than
floor(I/14) have zero clipped surplus. This finite interval covers
an optimum over all natural prices. [PriceSlope](../RCompress/Cost/PriceSlope.lean)
justifies the direction of bisection. If the slope exceeds 32,
earlier prices cannot do better. If below 32, later prices cannot
do better. A slope of 32 certifies a maximum. Retain the midpoint
itself because the optimal line may change between integer prices.
[DualBisect](../RCompress/Algorithms/DualBisect.lean) proves correctness
and at most floor(log₂(N))+1 trials for an interval of N prices.
[StrongBound](../RCompress/Cost/StrongBound.lean) lifts this to the
rounded byte-alphabet header bound.

## Stop when the incumbent cannot be beaten

Let R be the number of bits still available for the header to
reach a tie with the incumbent, after subtracting the exact data
bill. Apply the universal floor first. The remaining integer target
for the scaled surplus is T = max(0, 32 × max(0, R−2−2S) − 31).
The minus 31 follows from ceiling division. An overestimate of
the surplus could wrongly discard a strict improvement.

At a trial p that fails the target, any successful price j must
satisfy I + Jj ≥ T + 32j. For J > 32 this yields an inclusive
lower endpoint floor((T−1−I)/(J−32))+1. For J < 32 and I ≥ T
it yields an inclusive upper endpoint floor((I−T)/(32−J)).
The other failing cases rule out a successful price. See
[DualCuts](../RCompress/Cost/DualCuts.lean) and
[DualInterval](../RCompress/Cost/DualInterval.lean) for the exact
natural-number arithmetic and proof that the retained region
covers every still-feasible price. Use at least sufficiently wide
integers for products and saturating subtraction where indicated.

The seed estimates the command count C by filling each repeatable
suffix and tries the nearest integer to 23C/16. This is an
engineering heuristic motivated by a continuous entropy optimum.
Correctness does not assume a good guess. [DualTarget](../RCompress/Algorithms/DualTarget.lean)
checks that one seed followed by midpoint cuts gives exactly the
decision obtained by maximization. Each failed midpoint leaves
at most half the interval. The extra seed adds at most one to
the logarithmic bound.

[DualGate](../RCompress/Algorithms/DualGate.lean) verifies individual
rejects, and [DualSearch](../RCompress/Algorithms/DualSearch.lean)
lifts equality through every depth, mask budget and stored fallback.
The result is identical wire bytes, including in the presence of ties.

## Evidence

[DualStudy](../DualStudy.lean) uses 80 short price curves, checks
17,494 integer price points by direct evaluation and compares 640
targets with both outcomes. The seed alone hit only two exact
maxima. The threshold procedure used 1,380 probes. A seed can be
good for screening while leaving substantial uncertainty about the
precise maximum.

[The diagnostic replay](Data/Dual.csv) follows the independent
[gap rows](Data/Support.csv), including every budget. It constructs
the headers even after a rejection. All bounds held. The final
price and header bits matched on every source and segment. Counts
below are taken at each workload's largest budget. The first
column of costs is the number of exact header builds after the
old payload-only screen. Seeds and exceptional alphabets can skip
curve construction. The last two methods make identical cuts.

| Workloads | Old builds | Curves | One-probe cuts | Target cuts | New builds | Peak probes | Target probes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Whole files | 217 | 206 | 196 | 196 | 21 | 1,841 | 219 |
| First 64 bytes | 524 | 514 | 495 | 496 | 28 | 4,087 | 537 |
| First 256 bytes | 615 | 605 | 586 | 587 | 28 | 5,085 | 632 |
| First 1,024 bytes | 512 | 502 | 482 | 483 | 29 | 4,451 | 527 |
| Chunks | 5,596 | 5,421 | 5,138 | 5,160 | 436 | 48,329 | 5,947 |

In the chunk pool 4,021 strong bounds attained the actual header
length. The total slack was 2,152 bits and the largest was eight
bits. Record every miss. Interval certificates are one-sided.
Failure to reject does not certify that a challenger wins.

[The frontier table](Data/DualFrontier.csv) has four strategies per
workload and budget. It compares only the differing header work on
eligible challengers. All four strategies have the same final cost
in bits. Minimize three counts separately.

* Charge 32,274 depth probes and 1,188 overlay cells for each
  remaining exact grid.
* Charge 828 group-price queries for each grid and 648 per curve.
* Charge 660 line visits per trial.

In the 1,504 sets, base, one probe, peak and target appear on
1,504, 1,478, 23 and 294 frontiers respectively. Keep equal
points. Charging all three dimensions at unit price for illustration
gives 16,794,738 for one probe and 16,387,518 for target over
the 178 final-budget chunks. Whole files instead give 612,348
and 620,928. No hardware winner follows. The model excludes
training, common costs, memory ownership, allocation, conditional
branches and line addition and comparison costs. Group prices can
vary widely in cost. Measure these separately in an independent
implementation.

## Replay and implementation notes

Use the [input setup](Corpus.md) and the [previous study](BrotliHoles.md).

```bash
set -euo pipefail
export LC_ALL=C
lake build Vectors DualStudy
exe=.lake/build/bin/DualStudy
v=.lake/build/bin/Vectors
$exe --oracle
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/dual-part.csv
    if [ "$first" = yes ]; then head -1 .lake/dual-part.csv; first=no; fi
    tail -n+2 .lake/dual-part.csv
    $v br-dual 21 < "$f" > .lake/cut.br
    $v br-gaps 21 < "$f" | cmp - .lake/cut.br
    brotli -dc .lake/cut.br | cmp - "$f"
  done
} | cmp - Research/Data/Dual.csv
$exe --frontier Research/Data/Support.csv Research/Data/Dual.csv | cmp - Research/Data/DualFrontier.csv
```

Each of the 11 files matched the gap-search vector byte for byte.
Brotli CLI 1.2.0 recovered all sources. In an independent port,
retain integer arithmetic and the field-omission guard. A compact
array of the six column charges per price condition can replace the
explicit expression tree. The peak has diagnostic value. The
target procedure only answers one incumbent comparison and its
reported line need not attain the global peak.
