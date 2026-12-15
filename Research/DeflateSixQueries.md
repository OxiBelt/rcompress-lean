# Fewer measurements when DEFLATE bounds the input

The [seven-coordinate summary](DeflateSevenProbes.md) captures the
entire price function of the runs of one nonzero code length.
Two questions about measuring that function have different answers.
Here a measurement requests an optional price at a numerical
pair of direct and repeat widths, each from zero through seven.
It does not require the two prices to occur in a particular
complete metadata tree. A plan can use earlier answers.

## Unbounded collections

[DInfoModel](../RCompress/Formats/Deflate/DInfoModel.lean)
constructs k^7 distinct reachable banks, parameterizing
multiplicities of runs with additional counts 0, 7, 8, 3, 4, 5
and 6. Each of the seven parameters ranges from zero to k−1.
The bank map is injective. Give failure digit zero and encode
success by the returned price plus one. Each response on this
family is below 280k+2. Fixed-length adaptive transcripts inject
into the natural numbers below (280k+2)^n for n requests.
At k = 282^6+1, six responses cannot separate the family.
The proof needs only a symbolic numbering, with no allocation
of a k^7 array. Seven requests attain the bound by the fixed
policy from the earlier study. The lower bound allows adaptivity
but excludes external input-dependent information.

## A line of collisions that misses real headers

[ReducedTariff](../RCompress/Formats/Deflate/ReducedTariff.lean)
uses the following six (direct,repeat) pairs.

    (7,4) (5,7) (4,7) (2,5) (2,7) (1,0)

If two seven-counter banks agree on these pairs, their
coordinates are related by the integer equations in `Along`.
Taking any nonzero step between distinct nonnegative solutions
forces the weighted sum

    8a + 9b + 4c + 5d + 6e

to reach 358 on at least one side. Each coefficient is the
smallest run length that can contribute that residue.
Summing over runs bounds this expression by the total number
of transmitted widths. The actual book count conditions imply
a strictly smaller total, so equality at the six probes
identifies the full price function. A checked pair of abstract
358-width inputs agrees on all six but differs at (1,1).
That pair is outside the admissible book range.

## Use and verification

For an unbounded generator keep the seven-probe schedule.
Where the book count proof applies, six suffice as an equality
test or a stored signature. Parsing the run list once for the
counters can still cost less than requesting even six independent
prices. The result is an observation bound under an explicit
interface, without a processor-speed claim.

[DInfoStudy](../DInfoStudy.lean) sweeps a box of 2,187 inputs.
The fixed seven-request policy gives 1,539 classes after six
observations and 2,187 after seven. [DSixStudy](../DSixStudy.lean)
uses all lists of up to four runs of lengths 1 through 15.
At four runs the 50,625 examples give 1,386 distinct bank
values and the same number of each signature. Each signature
is a function of the bank, so the cardinality check detects
any collision over these test inputs. Replay the
[unbounded-family sample](Data/DInfo.csv) and the
[bounded sweep](Data/DSix.csv) with

```bash
set -eo pipefail
lake exe DInfoStudy | cmp - Research/Data/DInfo.csv
lake exe DSixStudy | cmp - Research/Data/DSix.csv
```
