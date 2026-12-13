# Sharing match prices before the literal count is known

The [exact parser](ZstdExact.md) can revisit a match at position j
from every start i in [max(0,j−L),j]. Its match length, offset and
continuation are independent of the pending literal count j−i. The
new algorithm delays just the literal-length part of the transition.
This removes a product of the match and literal limits from the
worst-case number of pricing operations.

## Factorization

Build the same indexed spans and sweep backwards. At j the table
already holds every required continuation at j + n. For a match of
length n and distance d, use v = d + 3 and p = j − i.

1. For each **nonfinal** continuation, apply the ML transition. Add
   the match extra bits, its ML update width, and the exact nonfinal
   OF charge. Keep its original LL class and the new ML class. Keep
   the match and a reference to the continuation for reconstruction.
2. For a **final** match use the ML predecessor of successor zero.
   Add 17 initial bits, the ML and OF extra fields and the raw literal
   cost of the entire trailing residue. Set the pending LL class to
   zero. Omit both state updates from this charge.
3. Prune each of these two groups separately with the
   [class-sensitive comparison](FSEGap.md). For each visit, supply p,
   apply the LL transition, add 8p and the LL extra bits, and include
   the LL update width only for the nonfinal group. Rejoin the literal
   continuation, prune, and publish the row as before.

[assign_last and assign_prev](../RCompress/Algorithms/ZstdStage.lean)
prove the factorization for the complete entry, including its path.
`monotone` proves that a discarded candidate stays covered for every
legal p. In the nonfinal case this is precisely the one-column
transition inequality. In the final case the two LL inputs coincide
and the same width is charged to both. Comparing a final match and
a nonfinal one before p is known would skip this hypothesis.

## Certificates

* [StagedRow](../RCompress/Algorithms/ZstdStagedRow.lean) proves that
  every original offer is represented before pruning and that the
  survivors suffice at any admissible literal count. At most three
  nonfinal entries survive. All final alternatives have LL class zero,
  so the one-dimensional comparison is total. At most one survives.
* [StagedTable](../RCompress/Algorithms/ZstdStagedTable.lean) stores
  those records once per position. Its two table invariants track
  match offers and complete paths respectively. `equal_score` proves
  equality with the exact parser's minimum.
* [StagedLabels](../RCompress/Cost/StagedLabels.lean) proves the
  stronger invariant that at each boundary the full sets of retained
  (LL,ML,bits) triples coincide. Coverage in both directions and
  antisymmetry force this equality. Each set has unique labels, so
  row lengths and subsequent candidate counts agree too.
* [StagedSource](../RCompress/Formats/Zstd/StagedSource.lean) composes
  the same graph, caps and adaptive literal horizon with the block
  interface. Exact bit minimization and the additive wire guarantees
  carry over. A choice of the same score need not reconstruct the
  same token path.

## Charges, storage and decision rule

At j let C count the unpruned match offers, R the retained pending
entries and V = min(j,L) + 1 the visits. The baseline evaluates VC
complete prices. The new method evaluates C partial prices and VR
adjustments. If a full evaluation costs f, a preparation costs t
and an adjustment costs a, staging is cheaper exactly when

```text
tC < max(0, fC − aR) · V.
```

[StagedWork](../RCompress/Cost/StagedWork.lean) proves the crossover,
the same number of offers before staging, and the following upper
bounds for N bytes and match limit U. The baseline uses at most
4N(L + 1)U complete match proposals. With unit charges the factored
work uses at most 4N(U + L + 1) proposals and adjustments. These are
costs for the match pricing stage. Common index construction, literal
propagation, span scans, materialization and tracebacks still matter.
In particular there is a pass for each of the two groups. Charge that
work when choosing t. The adaptive comparison parse is common to both
schedules. The extra table has N rows and at most 4N pending records.
This logical count excludes the actual representation of persistent
lists, retained paths and indexing arrays.

A possible streaming implementation needs records only for the next
L positions when following the literal branch. A completed path may
refer further back through its reconstruction pointers. The current
prototype reserves the entire table. Recycling and lifetimes require
separate proofs.

## Measurements and counterexample

[The paired report](Data/Staged.csv) charges the three events one
unit each. It checks every row's label set and records logical entries
across blocks, plus the maximum records in any one row. The frontier
compares pricing work and extra table capacity at equal minimum score.
All 11 workloads retain both options. On ptt5 the count falls from
610,165,934 to 68,235,027 with 932,654 pending records across 126
blocks. On alice29.txt it falls from 37,383,652 to 10,574,452.
On kennedy.xls both the three-entry and four-record bounds are attained.
These are abstract counts. Neither the new records nor the extra
control flow are free.

The tests use 4 KiB blocks, 4,096 buckets, depth 16, length cap 128
and the minimum horizon that keeps the earlier additive parse legal.
All 22 new streams passed both decoders. All 11 explicit-offset lengths
matched the [earlier report](Data/ExactFrames.csv), although eight
byte strings differed. After repeat repricing kennedy.xls and lcet10.txt
each saved one byte and ptt5 grew by one. This is no basis for assuming
a consistent change in size.

[StageTie](../RCompress/Experiments/StageTie.lean) verifies a 13-byte
example. One solver follows a distance-four match of length seven
with two literals. The other uses lengths five and four at distances
four and one. Both score 67 bits. The complete frames have 21 bytes
each and differ. If later implementation needs byte reproducibility,
choose the schedule explicitly and preserve its tie order. Semantic
round trips and equality of all price sets do not enforce that order.

## Reproduce

Prepare the [corpus](Corpus.md) and [direct implementation](ZstdExact.md).
The optional `--compare` builds both full tables and checks all rows.
Without it, the report infers direct proposal counts from the equality
proof and leaves the changed-block count blank.

```bash
set -euo pipefail
lake build
lake test
lake exe StageStudy --ties
.lake/build/bin/StageStudy --compare .research-cache/corpus/*.bin > .research-cache/staged.csv
cmp .research-cache/staged.csv Research/Data/Staged.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
for f in *.bin; do
  for m in direct priced; do
    wire="$f.stage-$m-4096-16-auto-128.zst"
    "$v" zstd-staged "$m" 4096 16 auto 128 < "$f" > "$wire"
    "$v" unzstd 1100000 < "$wire" | cmp - "$f"
    zstd -qdc < "$wire" | cmp - "$f"
  done
done
```
