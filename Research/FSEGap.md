# The cost of changing the successor state

A local price for an FSE symbol can be off by one bit. Multiplying that
error by an arbitrarily long continuation gives an unnecessarily weak
bound. We can bound the **total difference** by a single bit for one
column. With the [predefined cost classes](ZstdQuotient.md) this gives
an exact way to compare partially priced suffixes.

## One FSE column

For two states a and b, define I(a,b) = 1 if a > b and 0 otherwise.
Consider two inverse transitions on the same symbol in the same table.
Let the input successors be y and z, the predecessors x and w, and the
widths u and v. [Table.gap](../RCompress/Cost/FSEGap.lean) proves

```text
u + I(x,w) ≤ v + I(y,z).
```

The proof uses the [layout precondition](FSE.md). A symbol's states
are in ascending physical order. Within the narrow or wide part of
its partition, rank is monotone in the successor. Crossing from a
narrow interval into a wide one adds a bit but places the predecessor
before every narrow predecessor. The opposite crossing saves a bit.
RLE has a separate one-cell proof. No frequency model or randomized
source is needed.

Sum the inequalities along the two paths. Each intermediate indicator
cancels. `Trace.gap` and `Trace.ordered` hold for any finite sequence
of shared table and symbol pairs, including table changes, provided
each active symbol satisfies the layout condition or uses its RLE
table. When y ≤ z, the first total is at most the second and they
differ by at most one bit. The statement compares the same symbols.
It gives no bound for replacing a different message by a similar one.

## Exact dominance with predefined tables

A state class is a pair of integers (LL,ML) in [0,3] × [0,2]. OF width
is already independent of the successor. Project the previous theorem
using the canonical representative of each class. For two classes
a and b set

```text
D(a,b) = I(a.LL,b.LL) + I(a.ML,b.ML).
```

[future](../RCompress/Cost/QuotientGap.lean) bounds the difference
between a and b by D(a,b) on *every* common sequence of earlier symbols.
Encoding proceeds backwards. A continuation of this calculation is a
prefix of the original stream. Earlier extra fields are identical and
cancel. The difference is directed. Interchanging a and b changes the
test. The executable search in `Gaps.lean` starts with zero differences
and maximizes one-step width difference plus the previous continuation
bound. Both tables stabilize by horizon two, with the third iteration
confirming equality. This experiment guided the proof.

The bound is exact. [challenge](../RCompress/Cost/ZstdDominance.lean)
constructs two requests simultaneously exercising the two columns.
A kernel check covers all 144 ordered class pairs. Thus suffix u can
replace suffix v at every future update-bit query exactly when

```text
u.bits + D(u.state, v.state) ≤ v.bits.
```

Here `bits` is an accumulated integer cost in the same bit units. The
queries use sized, predefined-compatible sequence values. The necessity
direction uses that entire query domain. A restricted parser might
admit fewer queries. The sufficient direction continues to hold on
a subset. A two-bit lead suffices independent of the classes. A
one-bit lead can fail. `one_fails` checks the latter.

## Storage, work and limits

[ThreeLabels](../RCompress/Algorithms/ThreeLabels.lean) maintains the
undominated records, carrying arbitrary additional traceback data.
Reject a new record if an existing one covers it. Otherwise remove
records covered by the newcomer and insert it. The triangle inequality
for I proves transitivity. `pruned` proves membership, coverage of
every input and pairwise incomparability.

With equal ML class, two integer-cost labels are always comparable.
If their prices differ, the cheaper has at least a one-bit advantage,
enough for the single remaining column. If they tie, the smaller LL
class suffices. Thus at most three records remain. The bound holds
after each insertion. Each insertion performs at most three rejection
tests and three removal tests, giving linear work on a stream of
valid candidates. The three-record bound excludes input enumeration,
other boundary positions and reconstruction paths.

One can do better on independent choices. If every pair of two
column decisions is feasible, with additive costs and no interaction,
minimize (cost, class) lexicographically for each column. The pair
covers every other combination, as proved in
[independent](../RCompress/Cost/IndependentChoices.lean). The
`Label.push_monotone` theorem is the extension rule for an earlier
sequence given a **nonempty** suffix. The very last sequence requires
the omitted-update rule and its own initial cost.

The dominance result concerns common extensions of comparable suffixes.
Before using it for actual block bytes, ensure future eligibility is
the same and transfer effects such as literal header size, sequence
count, repeat history, alignment and dictionary access separately.
For example, equal payload bit count alone cannot justify merging
records on different sides of a count-header threshold. The results
are independent of machine word width and cache behavior.

## A wire-level necessity witness

The first search examined 1,215,450 two-match options with independent
literal and match splits. Each menu collapsed to one label. Imposing a
common output boundary produced a different result. A 33-byte suffix
alternates 0 and 1 starting at 0. Use two distance-two matches, 15
literals, 18 copied bytes, and end the first match at byte count 26.
For l literals before the first match, the two match lengths are 26 − l
and l − 8. There are 15 − l literals before the second. These constraints
give five variants with both match lengths at least three.

| l | Class | Reverse chain bits | Frame A | Frame B | Frame C |
|---:|---|---:|---:|---:|---:|
| 11 | (1,1) | 20 | 39 | **42** | 45 |
| 12 | (0,2) | 20 | **38** | 43 | 45 |
| 13 | (1,0) | 21 | 39 | 43 | 45 |
| 14 | (0,1) | 21 | 39 | 43 | 45 |
| 15 | (3,0) | 20 | 39 | 43 | **44** |

The chain column excludes the common 17 initial bits. Frame columns
are complete byte lengths. Prepend the following sequences in forward
order. Each triple gives the number of zero literals, actual distance
and match length.

* A uses (1,1,3), (1,1,3).
* B uses (5,5,3), (1,1,5).
* C uses (2,1,3), (2,1,5), (2,1,5).

Those prefixes align the one-bit advantages with byte boundaries.
[ThreeWinners](../RCompress/Experiments/ThreeWinners.lean) proves the
suffix expansions, retained list, valid prefixed parses, complete
frame lengths and unique winners **within this menu**. There is no
assertion that these are globally minimal streams for alternating data.
Any strategy that must retain a subset of these variants before seeing
the prefix and preserve all three minima needs three variants.
All 15 streams passed the external Zstandard CLI and Lean decoders.

## Reproduce

The tests include the 144 explicit pair challenges, 720 longer
continuations, all 4,096 ways to assign two adjacent integer costs
to twelve classes and the wire witnesses.

```bash
set -euo pipefail
lake build
lake test
lake exe Gaps
mkdir -p .research-cache/vectors
cd .research-cache/vectors
v=../../.lake/build/bin/Vectors
for k in a b c; do
  "$v" zstd-cut "$k" source < /dev/null > "$k.src"
  for l in 11 12 13 14 15; do
    "$v" zstd-cut "$k" "$l" < /dev/null > "$k$l.zst"
    "$v" unzstd 52 < "$k$l.zst" | cmp - "$k.src"
    zstd -qdc < "$k$l.zst" | cmp - "$k.src"
    wc -c "$k$l.zst"
  done
done
```
