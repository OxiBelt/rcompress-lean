# Fee ordering before match verification

The previous [learned-price parser](Reprice.md) computed every complete
match before ordering the successful intervals by distance fee.
The byte tests for a long match can be wasted if an earlier, cheaper
source already covers all lengths it can supply. This experiment
separates two questions. How many input bytes must be compared, and
how much additional ordering work does a deferred test require?

## Interchange law

Consider a row of at most D prior positions. A partial function turns
a position j into a match interval, failing on a collision or when the
source is outside the history window. Its fee key is f(i−j). Whenever
the test succeeds the interval has the same fee key. The
[stable filtering proof](../RCompress/Core/StableFilter.lean)
establishes the following identity for arbitrary element types, partial
maps and natural keys satisfying this condition.

```text
filterMap test (stableSort bySource xs)
  = stableSort byInterval (filterMap test xs)
```

The proof characterizes a stable insertion by the strictly cheaper
prefix and the remaining suffix, which includes all ties. It also
justifies decorating each source with one cached key. The stability
requirement matters. Swapping equal-price distances can change the
chosen offset, its history requirement and the next trained tree.

[Deferred search](../RCompress/Algorithms/Deferred.lean) filters
out-of-window entries, orders the rest by fee and tests only for
a strict extension of the covered length m. If m reaches the maximum
permitted by the format and remaining input, stop. Otherwise compare
the bytes at offset m first. On equality verify offsets below m and
then continue above it. Reuse the [guarded LCP proof](../RCompress/Algorithms/Longer.lean).
A failed test adds no interval. A successful test emits exactly the
portion above m. The exchange law proves equality of the **ordered
list** of retained intervals. Stopping on the first expired source
after an arbitrary permutation would be unsafe.

## Skip sorting a certified prefix

For each distance symbol j define its price p(j) as its width or
escape fee plus its extra-bit count. All distances with this symbol
share this price. Scan the 30 entries backward and mark j when p(j)
is at most the minimum of all later prices. The final entry is always
marked. [FareMarks](../RCompress/Algorithms/FareMarks.lean) proves the
exact suffix-minimum predicate and uses monotonicity of the band index
to transfer the bound to distances. The table has 30 flags and needs
29 comparisons with a carried minimum. It is built once per tree and
escape fee.

The hash chain visits distances in increasing order. For a marked
symbol keep the current distance first. No later valid distance can
cost less, and the stable order favors this one on a tie. After a
strict-extension test continue with the remaining depth budget. At
the first unmarked symbol, sort only the remaining eligible sources
including the current one. A certificate covering the whole row can
avoid sorting entirely. Even this version can stop on a full match
before materializing all visits. [Shortcut](../RCompress/Algorithms/Shortcut.lean)
shows equality for any conservative certificate. An always-false
predicate is valid. An optimistic predicate that misclassifies a
single cheaper continuation need not preserve the optimum.

[OrderEngine](../RCompress/Pipeline/OrderEngine.lean) proves identity
of complete parses, all intermediate policy states and final selected
streams for any input, preset, depth and exploration schedule. This
is a stronger requirement than equality of prices. No change to the
wire reader is needed.

## Cost model and limits

For one row with m in-window candidates and maximum comparison length U,
let B be the ordinary number of byte-pair tests. The
[charge proofs](../RCompress/Cost/SortCharges.lean) establish that
both deferred variants have the same modeled count, bounded by
min(Um,B+m). For any one losing comparison, the initial probe can
cost one extra test if it agrees but an earlier byte differs. The
proof charges collisions as well as real matches. Ordinary comparisons
and successful intervals are counted together by a verified fold.

For guided ordering let S be the number of positions sent to stable
sorting and G the number of flag lookups. If S is zero then G ≤ m.
Otherwise S + G = m + 1. A failed flag check and the first sort input
refer to the same candidate. In a model charging K per sort input
and H per lookup, guidance beats or ties full deferral precisely when
H × G ≤ K × (m − S). Apply the same equation to a file's summed
counts. Charge the 30-entry setup separately if significant. Counting
sort inputs treats each key equally. The actual stable sort has an
O(S log(S+1)) comparison upper bound and O(S) scratch. No weight in
this model represents elapsed CPU time.

## Data

The [corpus table](Data/Sort.csv) evaluates the first strict step on
the same eleven inputs as the learned-price study, with depth 16 and
65,536 slots. The [synthetic table](Data/SortSynthetic.csv) crosses
three lengths, three depths and two hash sizes with uniform, periodic
and mixed inputs. Each workload has its own frontier in byte tests,
sort inputs and flag lookups. A common token path, emitted size and
decoder history make no distinction here.

| Total across the corpus | Byte-pair tests | Sort inputs | Flag lookups |
|---|---:|---:|---:|
| Verify then order | 778,523,805 | 35,901,855 | 0 |
| Order then verify | 97,900,278 | 36,085,297 | 0 |
| Guided | 97,900,278 | 8,756,872 | 26,748,464 |

There were 2,525,368 rows with fewer tests and 4,594 with more.
On ptt5 alone the change is from 590,045,216 to 47,588,699 tests.
Guidance bypassed sorting for 1,857,886 nonempty rows across the
corpus. At K = H = 1, guidance wins against full deferral only on
ptt5 and sum. At K = 2 and H = 1, guidance wins on all eleven. With
one hash slot, length 2,048 and depth 64, the mixed synthetic case
has 850 test reductions and 889 regressions. Eager sorting processes
only 167 real matches there, compared with 128,992 positions in full
deferral. A high collision rate can make the verification-first
alternative attractive.

## Reproduce and transfer

Use [the public corpus protocol](Corpus.md) and run from the root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe SortStudy | cmp - Research/Data/SortSynthetic.csv
lake exe SortStudy .research-cache/corpus/*.bin | cmp - Research/Data/Sort.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  "$v" reprice best 16 < "$f" > "$f.reprice.best"
  for mode in eager deferred guided; do
    "$v" fee-order "$mode" 16 < "$f" | cmp - "$f.reprice.best"
  done
done
```

All 33 comparisons were byte-identical to the separately decoded
mixed schedule. The [tests](../Checks/FeeOrder.lean) also compare
the flags with the direct backward minimum across all 32,768 offsets
under twelve different price configurations.

A future implementation can combine the flag, band identifier and
fee in one table record. Rebuild it on every book or escape-fee
change. Keep the depth truncation before reordering. Preserve the
original chain order among ties, especially for a collision-heavy
index. Preserve the strict extension guard's bounds before reading
the target byte. The projected costs exclude cache behavior, guard
branch prediction and memory allocation. Compare those separately
before selecting a search strategy.
