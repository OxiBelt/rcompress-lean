# Prune sparse FSE without losing byte optimality

The [sparse table DP](SparseFSE.md) retains up to eight header
residues at each combination of total mass and zero-run phase. Many
records can never improve a future byte cost. This refinement removes
them and stops building suffixes whose remaining mass cannot fit.

## Exact continuation order

Let a suffix have header length `H` and transition length `T` in
bits. A future prefix adds `h` and `t` to those respective lengths.
Treat the two phases as independent. Constants such as the initial
states and marker can be included in the future costs or applied
equally to both choices. With identical mass and zero-run state,
the candidate `a` dominates `b` for every continuation exactly when

```text
H_a + T_a + ((H_b mod 8 + 8 - H_a mod 8) mod 8) <= H_b + T_b.
```

For sufficiency, raise the first header length to the same residue
as the second and use combined-bit dominance. For necessity choose
`h = 7 - H_b mod 8` and `t = 7 - T_b mod 8`. These phases put the
rival immediately below both byte boundaries. [ParetoPhase](../RCompress/Cost/ParetoPhase.lean)
proves the equivalence directly for two integer floors and proves
the order invariant under each DP extension. Restricting the set of
future prefixes might allow additional pruning.

## Work and memory

* A predecessor contributes either zero or a positive power of two
  to the absolute mass. With `r` positions still unassigned, `u`
  mandatory among them, the missing mass must be at least `u` and at
  most `r*2^(d-1)`. Its binary digit sum cannot exceed `r`.
  Adding any power of two increases the number of set bits by at
  most one. [MassScreen](../RCompress/Cost/MassScreen.lean) proves
  that moving back through a feasible solution preserves the tests.
  Only necessity is needed.
* Index groups by `4*mass + phase`. Discard a new candidate if
  any incumbent dominates it. Otherwise remove the incumbents it
  dominates and insert it. [PhaseFrontier](../RCompress/Algorithms/PhaseFrontier.lean)
  proves coverage, containment and pairwise incomparability. Equal
  header residues are always comparable. The group length is at
  most eight. [PhaseArray](../RCompress/Algorithms/PhaseArray.lean)
  verifies the indexed fold and the bound over the full row.
* [PhaseDP](../RCompress/Algorithms/PhaseDP.lean) covers all complete
  solutions. [FastPhase](../RCompress/Algorithms/FastPhase.lean)
  tabulates the mass test, obtains truncated-field lengths without
  generating bits, and fuses candidate generation, gating and
  insertion. It agrees exactly with the reference row. No full
  candidate list is required. At accuracy six the index uses 260
  groups with at most 2,080 labels. This is a per-row limit. The
  current and next rows and their paths must be budgeted separately.
* [FrontierWork](../RCompress/Cost/FrontierWork.lean) proves a stronger
  comparison than a shared worst case. Every surviving key has a
  representative in the original exact row. Survivors have distinct
  keys. No suffix ever has more survivors than that row and total
  attempted extensions cannot increase. Insertion may perform up to
  sixteen dominance checks for a non-dominated new candidate.
* [PrunedChoice](../RCompress/Algorithms/PrunedChoice.lean) proves
  legal weight serialization and exact length equivalence. The
  [block simulation](../RCompress/Cost/PhaseFrame.lean) propagates equal
  price and outgoing book through the frame selector for any
  block-local parser. This preserves frame length and state. Tied
  normalized distributions can change the compressed bits.

## The eight-label case

Zero-based blocks 6 and 7 of identity-parsed `kennedy.xls` reached
eight survivors at the same mass and zero phase. The charged counts
from the former were `[14,185,41,5,0,0,1,1,1,2,0,1]`. The
[witness](../RCompress/Experiments/PhaseWitness.lean) reorders those
weights, with two explicit zeros and a final inferred weight one.
It proves completeness and recovers the same observations.

After the last eight positions of the log-six table the surviving
suffixes all use mass 38. They have header costs 25 through 32 and
corresponding transition costs 27 down to 20. They are pairwise
incomparable. This proves sharpness for independent phase pruning
of a realizable group. It does not mean each continuation phase is
reachable from the fixed prefix of this particular histogram.

The first attempted prefix `[2,4,4,5]` adds the missing mass 26 but
assigns four bits to the most common weight. All eight normalized
completions exceed the payload size limit. With `[4,2,4,5]` every
one fits in at most 100 bytes including its tag. Lean proves both
claims. Tests check all eight rejections and all eight readbacks.

## Results and reproduction

The [84-book comparison](Data/Phase.csv) uses exactly the
[preceding study's inputs](Data/Sparse.csv). The full exact search
tried 3,863,126 extensions. Pruning tried 713,580, of which 530,266
passed the filters. There were 831,760 logical dominance tests.
The approximate method tried 574,857. On 33 books pruning tried fewer
extensions even than the approximation.

[Per-book frontiers](Data/PrunedFrontiers.csv) use bytes, attempted
extensions and peak retained labels. The approximate method appears
on 61 frontiers, pruned exact on 40 and baseline exact on none.
The dominance comparisons and gate construction are additional work.
No CPU timing or universal speed ranking is implied.

All prices were unchanged. Thirty-five of the 84 weight spellings
differed. Of 33 full frames, thirteen were identical and twenty had
different contents of the same size. All were decoded successfully by
Zstandard CLI 1.5.7. The independent 672-problem signed-table oracle
also checks the pruned search. The phase test compares 20,736 cost
pairs over all 64 incoming phase combinations.

```sh
lake build PhaseStudy SparseStudy Vectors
lake exe SparseStudy --oracle
tool=.lake/build/bin/PhaseStudy
"$tool" .research-cache/corpus/*.bin | cmp - Research/Data/Phase.csv
"$tool" --compare Research/Data/Sparse.csv Research/Data/Phase.csv | cmp - Research/Data/PrunedFrontiers.csv
for file in .research-cache/corpus/*.bin
do
  for mode in pruned-only pruned pruned-dp
  do
    .lake/build/bin/Vectors zstd-code "$mode" 131072 16 < "$file" |
      zstd -qdc | cmp - "$file"
  done
done
```
