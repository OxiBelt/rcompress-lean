# A per-book lower bound from mandatory starts

A [header query](DeflateHeaderGate.md) can often be
avoided if the known floor is close to the actual price.
The alphabet of data widths is available before header
optimization. This allows a bound stronger than 83 alone.

## Independent relaxations that add safely

Concatenate the literal/length and distance widths. A
run need not stop at the alphabet boundary. Record the
first value of each maximal positive run in order. For
example the two occurrences of 4 at the ends of
`[4,4,0,2,2,4]` belong to different runs. The recorded
list is [4,2,4]. Call its length r.

[ForcedStarts](../RCompress/Spec/ForcedStarts.lean)
proves that each marked position must be a direct width
command. Repeat 16 requires the immediately preceding
width and 17 and 18 only produce zeros. The recorded
events thus belong to any legal transmission, independent
of the chosen run lengths.

1. Let H be the least transmitted field count that includes
   the recorded widths in RFC order, at least four.
   Metadata costs at least 14+3H bits.
2. Price the cheapest valid run decomposition with
   **every** code-length symbol enabled at one bit.
   Let U include actual extra bits. This fictitious
   alphabet need not fit Kraft capacity.
3. Train an optimal prefix code at depth seven for the
   recorded events alone. Write D for its cost. These
   events already have a one-bit charge in U. Add only
   the difference D−r.

[StartLedger](../RCompress/Cost/StartLedger.lean)
proves the inequality on every command sequence.
[StartAlphabet](../RCompress/Cost/StartAlphabet.lean)
uses the observed mandatory symbols to bound H and
uses the actual complete codebook as a competitor
to establish D. [IntrinsicFloor](../RCompress/Formats/Deflate/IntrinsicFloor.lean)
takes the greater of 83 and 14+3H+U+D−r. It applies to
**any** compatible complete header of those data widths.

## Experiment

`lake exe DHFloorStudy` compares both book proposals on
the [sixty earlier workloads](Data/DHFloor.csv). Ten of
120 bounds equaled their exact header prices. Using both
floors before the query saved 16 more solves, bringing
113 down to 97. Aggregate lower and exact bits over the
normal training cases were 6,869 and 7,385.

[Corpus results](Data/DHFloorCorpus.csv) use the same
depth-16 parses as the [joint optimizer](JointHeader.md).
The ordinary book prices agree with its eleven results.
The floors totaled 5,593 bits against 7,285 actual.
The query count remained 21 out of 22. Nine parses had
no length-258 token, so these pairs could have been
recognized as identical without comparing header prices.

```bash
set -eo pipefail
export LC_ALL=C
lake build DHFloorStudy
lake exe DHFloorStudy | cmp - Research/Data/DHFloor.csv
.lake/build/bin/DHFloorStudy .research-cache/corpus/*.bin | cmp - Research/Data/DHFloorCorpus.csv
```

Use the [trained-block inputs](DynamicBooks.md) for the
corpus. The six-case `--quick` subset is the routine check.

## Costs and future use

A port can collect mandatory widths and their maximum
permutation index while already finding maximal runs.
Per book add one depth-seven package-merge instance of
at most 16 positive frequencies and one relaxed run solve.
The [candidate bound](../RCompress/Cost/HeaderRuns.lean)
is 141 per zero position and five per other position.
The last column counts run options at these actual run
lengths for both evaluations combined, before disabling
symbols. They sum to 2,831,148 across the synthetic
pairs and 154,462 across the corpus. The cost of these
bounds is real even when a full search remains necessary.
Caching or replacing the uniform-price solve can matter.
