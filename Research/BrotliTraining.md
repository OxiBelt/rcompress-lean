# Trained literal books and total wire cost

The [flat writer](BrotliFlat.md) gives a known cost and a compact
control. A learned prefix code can save many more bits on uneven
symbol distributions. It may spend disproportionately many bits
transmitting its widths. This study holds the literal events, one
final insertion and the surrounding header structure fixed, and
minimizes different parts of that cost.

## Objective and verified algorithms

Suppose a declared alphabet has n positions. Let hᵢ be the count
of event i. A feasible book must be accepted by the
[RFC 7932 prefix grammar](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.2)
and supply the same emitted word as the decoded book at every
observed symbol. Define the cost in bits as

```text
T = H + Σ hᵢ × length(wordᵢ)
```

where H includes the entire prefix description. A main singleton
is allowed and consumes zero bits per event. An unobserved symbol
may still have a positive width. There is no assumption that the
alphabet equals the support of the input.

1. [Training](../RCompress/Formats/Brotli/TrainBook.lean) applies
   the verified [package-merge machinery](../RCompress/Prefix/Histogram.lean)
   on positive counts. It handles an empty event list or one distinct
   symbol with a singleton. At least two live positions produce a
   complete assignment. Widening the Kraft denominator from the
   training cap to 15 preserves completeness. For an assigned tree
   take a minimum [prefix description](BrotliBooks.md).
2. [BookFloor](../RCompress/Cost/BookFloor.lean) classifies every
   successful spelling. A simple header costs at least 4 plus the
   declared identifier width. A regular auxiliary alphabet requires
   at least eight field bits, two mode bits and at least two payload
   bits. The singleton auxiliary form is longer. Thus every header
   costs at least L = min(4+alphabetBits(n),12).
3. [TrainRegret](../RCompress/Cost/TrainRegret.lean) proves global
   payload optimality at depth 15 for 1 ≤ n ≤ 32,768. If a is the
   trained book and b any accepted rival, T(a)+L ≤ T(b)+H(a).
   On the byte alphabet this gives an instance-specific regret bound
   H(a)−12 and, from the direct header construction, an absolute
   bound of 1,050 bits. The singleton for a constant byte source
   attains the global minimum.
4. [DepthBank](../RCompress/Algorithms/DepthBank.lean) trains every
   cap d from 1 through 15 for which the positive support fits 2^d.
   It deduplicates equal width arrays, retaining the deepest instance
   and considering deeper caps first. Reusing an equal array is safe
   even when cap choices do not produce contiguous groups of equal
   solutions. There are at most 15 distinct assignments.
5. [PriceGate](../RCompress/Algorithms/PriceGate.lean) skips the
   header search when L plus the exact payload cost is at least
   the incumbent total. All required counts, including those of
   possibly missing symbols, are validated by the feasibility proof.
   [DepthSelect](../RCompress/Algorithms/DepthSelect.lean) proves
   the returned price beats or ties every spelling of each trained
   array and the depth-15 result. It makes no claim that smaller
   caps preserve payload optimality.
6. [LiteralTrain](../RCompress/Formats/Brotli/LiteralTrain.lean)
   integrates this solver with the bounded insertion packer.
   `br-learn` optimizes the payload, `br-depth` optimizes combined
   bits over the trained family and `br-adaptive` compares the latter
   with the flat and stored alternatives. For a nonempty input up
   to 2^24 bytes, the adaptive size is the minimum **rounded byte
   count** of the three choices. For other sizes it uses stored
   blocks. Ties favor flat over trained, then stored over either.

## Exact oracle

A complete code with a depth-d leaf has at least d+1 active leaves.
The [fringe proof](../RCompress/Prefix/LeafBound.lean) counts
completed leaves plus remaining slots through a level. Each
unfilled level before the deepest leaf increases this count by at
least one. At completion all remaining slots vanish.

[TrainingRows](../RCompress/Oracle/TrainingRows.lean) enumerates
complete main arrays of n entries with maximum depth min(n−1,15),
matching Kraft mass and positive width at every observed position.
The theorem gives both directions and proves that every accepted
nonsingleton competitor has a representative, after zero extension.
[TotalHeader](../RCompress/Oracle/TotalHeader.lean) combines this
enumeration with the exact auxiliary optimizer. For n from 1 through
256 it proves global minimality of T, allowing extra active symbols.
The main-row count is bounded by min(n,16)^n. Do not run the raw
oracle on a full byte alphabet. Each row can require the entire
auxiliary search.

[HeaderCache](../RCompress/Oracle/HeaderCache.lean) compiles all
regular headers once for a fixed n. Histogram queries then filter
for support and compare dot products plus the cached header lengths.
The cached and uncached answers have provably equal total cost.
The cache needs storage proportional to the number of rows times
their representation size. It is a research oracle for small n.

## Counterexamples and measurements

[TrainStudy](../TrainStudy.lean) enumerates all count vectors over
{0,1,2,5} at n = 2 through 6. It checks all three emitted headers
and the payload lengths, then compares the objective and the regret
inequality. The [oracle file](Data/TrainOracle.csv) records every
strict loss by at least one cheaper-to-search alternative. Its width
arrays list the indices in symbol order.

* 5,456 histograms, 1,463 cached headers, 2,741,949 supported
  regular prices on varied sources and 82 uncached cross-checks.
* The payload winner lost on 1,754 inputs. Depth selection improved
  739 and eliminated the loss on 539. The other 200 improvements
  still missed the optimum.
* All 1,215 remaining misses had six positions with one missing
  symbol among positions zero through four and the other five
  present. Each of the 5×3^5 possibilities occurred. The cached
  winner assigned the missing symbol a code. The largest remaining
  difference was six bits.
* At counts [0,1,1,1,1,2], payload training and depth selection
  both give widths [0,3,3,2,2,2]. The cost is 25 + 14 = 39 bits.
  Widths [3,2,3,3,3,2] cost 18 + 15 = 33. These global comparisons
  used declared size six. Changing the declared size also changes
  the identifier cost in the simple grammar.

The [file and segment results](Data/BrotliTraining.csv) use all
11 [Canterbury inputs](Corpus.md), their first 64, 256 and 1,024
bytes and consecutive 16,384-byte chunks including singleton chunks.
These are overlapping study populations. Keep them separate.
Costs in the last three columns include framing and padding.

| Population | Cases | Feasible caps | Distinct | Priced | Bit wins | Byte wins | Train bytes | Sweep bytes | Adaptive bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Whole | 11 | 96 | 83 | 40 | 5 | 4 | 1,313,130 | 1,313,119 | 1,313,119 |
| First 64 | 11 | 108 | 18 | 18 | 7 | 7 | 631 | 609 | 607 |
| First 256 | 11 | 100 | 29 | 29 | 9 | 9 | 1,770 | 1,743 | 1,743 |
| First 1,024 | 11 | 96 | 44 | 35 | 9 | 9 | 6,240 | 6,217 | 6,217 |
| Chunks | 178 | 1,567 | 1,199 | 659 | 146 | 138 | 1,275,487 | 1,275,209 | 1,275,209 |

The diagnostic pass materializes even skipped headers and checks
every rejection. The priced count represents what the verified
solver evaluates. It excludes the independent diagnostic work.
In sum.bin at offset 16,384 the depth sweep reduced header cost
from 843 to 639 bits while payload cost increased by 88. The
rounded saving is 14 bytes. On whole files the aggregate saving
is only 11 bytes. These figures do not establish a universal
reason to pay for the depth sweep.

## Reproduction and porting notes

```bash
set -euo pipefail
export LC_ALL=C
lake build TrainStudy Vectors
exe=.lake/build/bin/TrainStudy
v=.lake/build/bin/Vectors
$exe --oracle | cmp - Research/Data/TrainOracle.csv
$exe --vectors .lake/trained-vectors
for f in .lake/trained-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
{
  first=yes
  for f in .research-cache/corpus/*.bin
  do
    $exe "$f" > .lake/train-part.csv
    if [ "$first" = yes ]; then head -1 .lake/train-part.csv; first=no; fi
    tail -n+2 .lake/train-part.csv
    for cmd in br-learn br-depth br-adaptive
    do
      $v "$cmd" < "$f" > .lake/data.br
      brotli -dc .lake/data.br | cmp - "$f"
      $v unbr 1100000 < .lake/data.br | cmp - "$f"
    done
  done
} | cmp - Research/Data/BrotliTraining.csv
```

All 60 synthetic encodings passed Lean and Brotli CLI 1.2.0.
Each of the 33 whole-file encodings also passed both decoders.
CI replays n ≤ 5 and the explicit n = 6 counterexample. The full
enumeration command above covers all sizes in the table.

For an independent implementation, compute the histogram once.
Preserve exact width arrays when deduplicating and the selected
tie order. A dot product prices a new tree without re-encoding
the events. Keep one best book and its known price while testing
the rest. For the byte alphabet the simple deduplication can keep
at most 15 arrays of 256 widths. The reference wrapper may build
intermediate lists, scan the source again for the flat comparison
and repeat some dot products. Those are not required by the
mathematical search. Test singleton support, missing interior
positions, the 14-to-15 payload reversal, every feasible depth
and equal rounded sizes. Qualify the time, space and latency
tradeoffs per workload before choosing an implementation.
