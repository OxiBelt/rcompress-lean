# Handoff · Indexed LZ candidates and bounded greedy parsing

The [small oracle](Oracle.md) enumerates token paths. To work on real
inputs we need an indexed match graph independent of which path will
be selected. The shared language is still `LZ.Step` and `LZ.Expands`.
No wire-specific entropy state is assumed here.

## From byte equations to intervals

Let A be the array containing preset bytes followed by the input. At
position i the history is A[0,i) and the remaining input starts at i.
A candidate at distance d begins at j = i−d. With U equal to the
smaller of the maximum length and the remaining byte count, compute
the longest common prefix L of the two suffixes capped at U.

`edge_copy`, `lcp_iff` and `edge_interval` prove that the legal lengths
at this distance are exactly the interval

```text
[max(1, minimum length), L]
```

when 1 ≤ d ≤ min(i, window). An inverted interval is empty. This
comparison uses the original target bytes, so ordinary overlap is
handled without replay. Always keep the domain bounds. Comparing
absent array entries alone is meaningless. `parse_initial` and
`parse_cons` link any chosen indexed path back to the byte relation.
`compareLoop` is the tail-recursive refinement. `continue_eq` permits
skipping any already proven prefix of the comparison.

## Hash-chain construction

Use the first three bytes of each suffix, filling unavailable bytes
with zero only for hashing. The implementation chooses a multiplication,
shift and modulo to make all three bytes affect the key. Its constants
are experimental. The proof requires only that equal three-byte
prefixes have equal keys. Zero requested slots is normalized to one.

Initially every bucket has an empty chain. For each new position,
store its bucket's old head in the position table. Prepend the
position to that bucket with a single immutable list cell. Older
tails are shared. For N total positions and B buckets this needs
N links, at most N newly allocated cons cells and B live bucket
heads in the logical construction. The index can also be represented
as N predecessor integers and B last-position integers with a sentinel.
Do not materialize an entire list per position. The index can be built
online with two bytes of lookahead, but the current executable has
the complete array available.

`HashIndex.correct` identifies each row with all earlier positions
having the same key in decreasing order. `present` proves coverage
for minimum lengths at least three. `Graph.near` bounds the number
of newer positions ahead of j by i−j−1. Consequently depth equal
to the window suffices even under complete hash collision.
`Graph.complete_iff` proves equality of whole paths with the reference
under those hypotheses. Smaller depths and smaller minimum lengths
still admit only valid copies, but may lose paths. Depth zero selects
only literals. A literal always exists at a live position.

`Graph.edges_iff` materializes the candidate graph for an exact
oracle. Greedy parsing instead visits the chain directly, stops at
the first expired source or maximum-length incumbent, and updates
only for strict improvements. Ties keep the earlier proposal.
`longestAt_exact` proves maximum length in the bounded graph and
`longestAt_full` in the complete domain. `Graph.encode_spec` proves
losslessness for every slot count, depth, input and preset history.

## Test the first byte past the incumbent

A candidate must beat an incumbent of length k to change the greedy
answer. If k ≥ U, stop. Otherwise compare A[i+k] with A[j+k].
A mismatch eliminates the candidate in one comparison. On success
scan [0,k), and if that also matches resume at k+1. The tested byte
is never compared twice. `longer_eq` and `Graph.update_eq` prove that
the winner does not change.

`check_count` proves the conventional comparison count min(U,L+1).
`probe_profile` states the exact alternatives. A winning candidate
uses exactly the conventional count. A failing candidate at k uses
one test. A mismatch *before* k when the guard agrees costs exactly
one extra comparison. `win` gives an arbitrary-length family saving
m comparisons. `loss` proves the two-versus-one case for prefixes
0,1,2 and 9,1,2. Do not assume the preliminary test is free.

For input bytes n after the initial position, token count T,
depth D and minimum length m, `Graph.Picks.cost` proves

```text
T ≤ n
visits ≤ D T
guarded comparisons ≤ ascending comparisons + visits
ascending comparisons + visits ≤ D (n + T max(2,m)).
```

The key accounting argument is that every tested legal match is
bounded by the final winner at that position. A failed short match
costs at most the minimum length before the guard charge. Sum over
the selected path, whose token lengths cover n exactly. Thus for
m = 3, at most 4Dn comparisons suffice independent of the maximum
match length. These counts exclude index construction, entropy
coding, token output, memory allocation, and control flow. The
instrumentation recomputes counts. It does not measure elapsed time.

## A nonmonotonic greedy result

`Graph.monotone_route` proves that increasing depth can only add legal
paths. Yet `Experiments.Depth.paths`, `still_feasible` and `larger`
establish the following regression at 64 buckets. Input bytes are
`0 0 0 0 1 0 0 0 0 0 0`. Both parses begin with literal 0, copy
(distance 1, length 3), literal 1.

| Depth | Remaining tokens | Fixed block bits | Bytes |
|---:|---|---:|---:|
| 1 | copy (4,3), copy (1,3) | 62 | 8 |
| 8 | copy (5,4), two zero literals | 67 | 9 |

The cheaper path remains feasible. Its second-to-last copy was
discarded by greedy length selection. This motivates exact suffix
pricing even when search depth is deliberately bounded.

## Reproduce

`lake exe Matches` compares 16,388 position graphs for all binary
words through length nine against the exhaustive oracle using either
one or 17 buckets. It then compares depths one and eight on all
32,767 binary words through length 14. The deeper parse gained bits
2,278 times and lost bits 200 times. The counterexample above is the
first loss in traversal order and changes rounded byte count as well.
`lake test` also checks preset histories, zero-depth behavior and
actual serialized fixed blocks.

Run the full [Canterbury inputs](Corpus.md) after building.

```bash
.lake/build/bin/Matches .research-cache/corpus/*.bin > .research-cache/matches.csv
cmp .research-cache/matches.csv Research/Data/Matches.csv
```

The [88 measured configurations](Data/Matches.csv) give one frontier
per member. Count fixed DEFLATE bytes including terminal overhead
via `serialized_size` and `tallyCost_eq`. Assume 16-lane direct
replay, track maximum distance and bucket count, and bill one work
unit per bucket initialized, six per indexed position for three key
loads, one head read and two writes, plus one per visited candidate
and guarded comparison. This partial model excludes arithmetic,
token serialization, bucket locality and allocation. The two fanout
choices have the same N-position links. The raw fixed block has no
wrapper or alternative stored-block fallback here.

On alice29.txt with 4,096 slots, depth one performs 182,895 guarded
comparisons against 182,327 ascending. Depth 64 performs 1,055,861
against 3,067,736. On xargs.1 with 4,096 slots, depth 16 gives
2,130 bytes and depth 64 gives 2,131 while also charging more work.
These are workload-specific results. No fixed winner is assumed.
