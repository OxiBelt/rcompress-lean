# Two indexes separated at the first change

An exact search can spend most of its time disproving longer matches in
one crowded bucket. This study makes **the length of the match** decide
which index must contain its source. It also recovers one whole class
of distances from a local certificate. Neither transformation consumes
the depth budget of the other. See the preceding
[fixed-price Bellman model](Shortest.md) for the objective.

## The split

Let `r(i)` be the initial run length of a byte at position i, zero beyond
the input. Include any preset history in the input. Compute all counts
backwards with a single adjacent comparison per row and default the
missing next count to zero. The independent definition uses a longest
common prefix at adjacent offsets. [RunEnds.table_exact](../RCompress/Algorithms/RunEnds.lean)
equates the two, including the terminal row.

For a legal n-byte match from j to i, if n exceeds r(i), then

* r(j) = r(i).
* The byte at j + r(j) equals the byte at i + r(i).

Indeed the first r(i) bytes agree, and the next byte differs from the
first. A shorter source run contradicts the first fact and a longer
source run contradicts the change. Overlap is legal throughout. `change`
proves both consequences from the independent byte equations.

Use the original three-byte hash through length r(i). Use a second
chain strictly above r(i), hashed by the first three bytes, r(i) and
the next byte. The executable key adds 1693 times the run length and
7573 times the next byte to the primary hash, modulo the positive
bucket count. The constants are experimental choices. They need no
randomness assumption. Both chains still check the actual bytes,
distance window and end bound. At a terminal run a dummy next byte
cannot create a false match. A single bucket is legal.

**Rejected shortcut.** Dropping the first index outright loses legal
matches. In `00 00 00 00 01` at position 1, distance 1 and length 3 are
legal. The two starts have runs of 3 and 4 and distinct secondary keys
with 64 buckets. [key_alone_fails](../RCompress/Cost/RunSolver.lean)
checks this counterexample in the kernel.

## Proof and implementation handoff

1. Construct the immutable buffer and full primary graph once.
   [Secondary](../RCompress/Algorithms/AdaptiveIndex.lean) parameterizes
   both the cutoff function and the second key. The only key obligation
   is equality on every match strictly beyond its cutoff. The query may
   return false positives. Traversing at most W strictly decreasing
   earlier positions suffices for a window of W.
2. Clip the lower graph's maximum length by the cutoff. Raise the
   upper graph's minimum to at least cutoff + 1. Literals exist on both
   sides. `split_iff` proves that the union is the full legal graph when
   minimum length is at least three and depth equals the window.
3. Reuse nearest-distance intervals with separable copy prices
   nondecreasing in distance at fixed length. Evaluate both rows against
   **the same suffix table**. [combine](../RCompress/Algorithms/PartitionSolver.lean)
   proves that choosing the lower score, taking the left on ties,
   minimizes the union for arbitrary suffix prices.
4. [The guarded version](../RCompress/Algorithms/RunSolver.lean)
   suppresses a search when its interval is empty. When i is positive
   and the previous byte equals the current one, every lower length is
   feasible at distance one. [Unit coverage](../RCompress/Algorithms/UnitDistance.lean)
   proves feasibility even across the history boundary. A price
   monotone in distance makes all other distances redundant on this
   interval. Directly price the interval once. The previous byte guard
   requires a nonempty window. This argument cannot discard repeat
   offset states or optimize copy-wave latency.
5. [adaptive_min](../RCompress/Formats/Deflate/Partition.lean) and
   [runs_min](../RCompress/Formats/Deflate/RunSolver.lean) bound the
   emitted **bytes** against any single final fixed DEFLATE block in
   the modeled grammar for the same input. Both have capped inflate
   round trips. This excludes dynamic codebooks, stored blocks and
   alternate block partitions. Ties can select different streams.

Pass the graph by value or reference through both the solver and the
trace builder. A first Lean draft specialized a row helper to a graph
expression. Inspection of the compiler output found index construction
inside the helper. That draft reached the 120-second limit on
kennedy.xls, lcet10.txt and ptt5. The revised `packOn`, `changeOn` and
`runOn` share an installed graph. `adaptive_eq` and `runs_eq` connect
the entry points to the proofs. Keep a setup counter in any later
implementation to detect accidental rebuilds.

## Charges and bounds

Write N for input bytes including any history, S for positive slots per
index, W for window, U for maximum length. The logical reservation
counts one cell per head, link and shared chain node, plus N run counts
when split. It is S + 2N for one index and 2S + 5N for both. This
reserves both head tables even when one could be recycled. The common
N + 1 suffix nodes, input and wire buffer are excluded. `capacities`
proves the exact three array extents. No claim is made about allocation
sizes, stack usage or lifetimes of compiler temporaries.

[Metered search](../RCompress/Cost/Adaptive.lean) counts tested chain
entries V, byte comparisons C including mismatches and copy length
prices P. A row visits at most W entries per chain and uses at most
U comparisons per entry. Worst-case work over the input remains
O(S + N(1 + WU + U)). Both alternatives retain the same worst-case
order. [counts, partition_count and guarded_count](../RCompress/Cost/PriceCounts.lean)
prove P is unchanged for every position. Indeed each admissible length
occurs once. For DEFLATE, P is at most 256 per row. `run_cost` proves
that V and C cannot increase with the guard relative to the two
unconditional scans. `uniform_work` proves zero chain visits and zero
chain comparisons on every interior row of a uniform input with enough
bytes left. The guard comparison is still charged.

The [illustrative model](../RCompress/Cost/IndexModel.lean) assigns one
unit to each tested candidate, byte comparison, length price and literal
price. The primary setup charges S head initializations plus 6N for
three byte reads, key formation, head lookup and grouped insertion.
The secondary setup adds S + 9N for a backwards run pass and another
key and chain update. These weights are assumptions. Charge one extra
literal when solving both halves and one unit per enabled guard.
Use B for rows evaluating both halves and G for enabled guards.

| Plan | Work | Index cells |
|---|---|---|
| primary | S + 7N + V + C + P | S + 2N |
| change | 2S + 17N + V + C + P | 2S + 5N |
| guard | 2S + 16N + B + G + V + C + P | 2S + 5N |

Each row uses its own V and C. The exact break-even condition for the
guarded plan under these charges is a saving in V + C strictly above
S + 9N + B + G. There is no charge for branch misprediction, cache
misses, allocator overhead, or a specific instruction set.
[The fused observer](../RCompress/Cost/FusedMeter.lean) reuses known
equal runs when reconstructing these counts. `census_eq` proves that
it reports exactly the unmodified scan's charges. Its own operations
do not enter the model.

## Results

* 2,046 small binary problems at one and 17 buckets agree with exhaustive
  enumeration. Additional checks cover zero requested slots, preset
  histories, collisions, the 258 cap, and a depth regression.
* On 4,096 zero bytes followed by one, visits were 1,015,168, 4,093 and
  0 respectively. The guarded plan still priced 1,015,168 lengths.
  At 64 zeros plus one, the primary plan costs 73,677 versus 134,127
  guarded. Building another index can lose even on ideal runs.
* All 11 [Canterbury](Corpus.md) files passed both new encoders, both
  decoders and byte equality with the single-index full-depth results.
  The combined raw DEFLATE size is 860,197 for 2,810,784 input bytes.
  The equality of actual bytes is experimental.
* [Primary and split counters](Data/Index.csv), [guarded counters](Data/Direct.csv)
  and [individual frontiers](Data/IndexFrontiers.csv) retain every file.
  At fixed optimal wire size, five files retain both primary and guard.
  Six retain only primary. No file retains the unguarded split.
  On ptt5 the guarded plan changes 7,597,193,202 visits to 20,656,532
  while increasing index reservation from 1,091,968 cells to 2,697,152.
  On kennedy.xls it leaves 1,123,426,158 visits and increases modeled
  work. Investigate long common prefixes that cross the first change.
  None of these observations establishes CPU throughput.

## Reproduce

Prepare the [corpus](Corpus.md) and the matching gzip envelopes from
[the packing study](BoundedWriter.md). Use the same toolchain and
65,536 slots. Run from the repository root. The optional independent
counter `IndexStudy --replay` can be particularly expensive on ptt5.

```bash
set -euo pipefail
lake build
root=$PWD
cd .research-cache/corpus
s="$root/.lake/build/bin/IndexStudy"
v="$root/.lake/build/bin/Vectors"
"$s" *.bin > ../index.csv
"$s" --direct *.bin > ../direct.csv
"$s" --frontier ../index.csv ../direct.csv > ../frontiers.csv
cmp ../index.csv "$root/Research/Data/Index.csv"
cmp ../direct.csv "$root/Research/Data/Direct.csv"
cmp ../frontiers.csv "$root/Research/Data/IndexFrontiers.csv"
for f in *.bin; do
  timeout 600 "$v" dp-fixed 32768 < "$f" > "$f.base.raw"
  for mode in dp-change dp-runs; do
    timeout 120 "$v" "$mode" 65536 < "$f" > "$f.$mode.raw"
    cmp "$f.base.raw" "$f.$mode.raw"
    "$v" inflate 1100000 < "$f.$mode.raw" | cmp - "$f"
    { head -c 10 "$f.index.gz"; cat "$f.$mode.raw"; tail -c 8 "$f.index.gz"; } |
      gzip -dc | cmp - "$f"
  done
done
```
