# Sparse prefix planning on compressed tokens

Given an LZ token sequence, find the prefix checksum states
needed to obtain a final state or another set of requested
positions. The problem is deliberately distinct from supplying
all output bytes. Positions include a preset history. If B is
the number of bytes already seen, a token emitting L bytes owns
the cuts B+1 through B+L. The cut at B belongs to the preceding
token or the preset.

## An independent specification

In `LZ.Demand`, `Closed` quantifies over **every** interior
position of every token. A set is closed if, whenever it
includes such a cut, it includes all the inputs required by
that cut's [recovery policy](EndpointRecovery.md).
A literal requires B. At count n a copy of distance d
requires B−d and B. It also needs B−d+(n mod d) if the
remainder is positive and d exceeds the recovery width.
These positions are strictly earlier. Validity comes from
the independent `LZ.Expands` relation.

A feasible set is closed and contains the requested roots.
The optimization criterion is inclusion. This asks for the
least set, which also minimizes cardinality, with no weights
or tie breaking. It fixes the local dependencies. The
[adaptive probe bounds](PrefixProbes.md) do not establish
that every arbitrary checksum computation must use this graph.

## Backward pass

1. `scan` checks distance, length and remaining output quota
   before registering each token with its absolute start. It
   accumulates the reversed order. `scan_iff` proves that a
   successful scan is equivalent to a valid expansion and the
   indicated exact endpoints under the absolute limit.
2. Initialize an ordered set of pending positions from the roots.
   Visit the token starts in descending order. `carve` removes
   only pending cuts beyond the current start. The maximum key
   strictly decreases on removal and the set loses an entry.
   `partition` proves the exact partition, and `unique` rules
   out duplicates.
3. Turn those cuts into queries. Insert all their dependencies
   into the surviving set, merging duplicate addresses. Prepend
   the queries to the execution list. The next pending set
   contains positions at or before this start. Final pending
   positions are the required initial history states.

`sweep` uses a left fold over the reversed tags. `solve` and
its unfolding laws provide the corresponding recursive view.
`prepare` includes validation and the final endpoint request.
`prepare_iff` characterizes success and the returned script.
The program records queries, never a copy of the expanded data.

## Least-set proof

A script refers to its initial requirements and all its writes.
`union_iff` proves that adding an earlier token preserves the
later footprint and adds exactly the missing inputs of demanded
cuts of that token. New inputs cannot be in the later output
interval, so closure of all later tokens is preserved. To see
minimality, let a competitor contain the roots and satisfy the
complete closure relation. By induction it contains the later
script's footprint. Its closure condition at the current token
then forces every newly inserted predecessor.

`Demand.exact` proves the conjunction of feasibility, inclusion
in every feasible set, a split at the initial history length
and distinct writes. `savings` proves increasing recovery
width cannot increase either number of jobs or initial seed
count. Increasing width can still increase the cost of an
individual job.

## Work and storage

Let N count output bytes, T tokens, J jobs, W history bytes,
and L the maximum token size, allowing one for literals.
For the final checksum, every token end is needed.
`Closed.endsIn` follows the dependency on the prior prefix
to the beginning. `floor`, `Least.output` and `compact` give

    T ≤ J ≤ N,   initial states ≤ min(W, initial history length) + 1.

The lower bound assumes the final endpoint is requested.
No upper bound proportional to T with a universal constant
independent of L follows. For arbitrary earlier roots the
corresponding older state may also have to be retained.

For the final request, apply the same interval argument to
each suffix. At a token boundary all pending positions lie
in the preceding W bytes including both endpoints. The
backward pass visits T starts and J distinct cuts. Each
removed cut has at most three inputs. There is at most one
unsuccessful maximum test per token. Under the balanced
tree model charging logarithmic cost per set operation, the
work after validation is O((T+J) log(W+2)). The transient
per-token cut and input lists take O(L) cells. Reversed
tokens and the stored script take O(T+J) cells in addition
to the O(W+1) pending set. These are algorithmic counts,
separate from managed allocation and compiler behavior.

## A one-byte change that forces a dense plan

Start with at least L+1 bytes of history. Repeat m copies,
each of length L and distance L+1. Assume the recovery width
is smaller than L+1. Number tokens from zero. For any cut k
in token j, 1 ≤ k ≤ L. The residual input is k−1 in the
preceding token, or the earlier boundary at zero. This
causes a suffix of required positions to grow backwards.
In fact the demanded positions are precisely the last
min(L,m−j) cuts of token j.

`Chain.closedTail` proves sufficiency by closing these suffixes
and the initial history under every dependency. `forced`
proves necessity by following the residual dependency from
a later end. `disjoint` and `count` count actual writes with
no repeated positions. The exact result is

    J = sum over j = 0…m−1 of min(L,m−j).

For m ≤ L this is m(m+1)/2. For m ≥ L it is
mL − L(L−1)/2. `early` and `cost` prove both formulas.
The savings relative to computing every prefix stop growing
once m reaches L. Neither the density result nor its proof
depends on the actual seed bytes.

`Chain.generated` links the result to an executable plan
over a valid expansion, and `Chain.deflate` certifies
L = 258, d = 259, m = 516. All three recovery widths 0, 2
and 4 give 99975 jobs for 133128 output positions.
The [synthetic runs](Data/ClosureSynthetic.csv) contrast
this with d = 258, requiring 516 jobs, and d = 1, requiring
1031. Price the dependency pattern before deciding whether
to accelerate a particular parse. A small token count is
insufficient evidence.

## Independent evidence

`ClosureStudy` builds a separate dense bitmask graph for each
small parse, enumerates every closed set and intersects the
ones covering each possible root subset. This oracle has
exponential cost and is limited to at most six prefix positions.
All 97542 closure checks across 568 shapes agreed. The harness
also checks reference replay, tight quotas and six invalid
token streams.

The [11 file rows](Data/ClosureCorpus.csv) use the same
[Canterbury data](Corpus.md) and greedy hash parse as the
endpoint experiment. Each stream has one root at the end
and empty initial history.

| Recovery width | Jobs | State reads |
|---:|---:|---:|
| 0 | 1203507 | 3344354 |
| 2 | 1203506 | 3344252 |
| 4 | 1202982 | 3342138 |

Across 452790 tokens and 2810784 output bytes the job count
is lower than the output count. The number of prefix-state
reads exceeds that count. Tree work, coefficient operations
and data movement remain costs. These measurements motivate
a comparison with bytewise replay or a hybrid evaluator.
They cannot establish faster decoding.

```bash
set -euo pipefail
lake build ClosureStudy
lake exe ClosureStudy --oracle | grep '568 token shapes, 97542 exact closures, 6 refusals'
lake exe ClosureStudy | cmp - Research/Data/ClosureSynthetic.csv
.lake/build/bin/ClosureStudy .research-cache/corpus/*.bin | cmp - Research/Data/ClosureCorpus.csv
```

## Handoff

Perform bounds checks before scanning from the end. Use distinct
absolute positions, keep the original chronological order of
tokens when evaluating, and retain every input of a token
until **all** its local cuts have consumed it. An in-place
prefix ring can otherwise overwrite inputs of a later local
query. A checksum-only traversal can skip writing regenerated
bytes. A caller that needs the output still has to generate
and deliver it. This milestone establishes graph structure
and counts. Check the interpreter against the independent
checksum folds before transferring the schedule.
