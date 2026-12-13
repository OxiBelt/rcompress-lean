# Reuse one index and one fixed solve per end cut

The [first partition optimizer](BlockCuts.md) repeats two kinds of
work. Overlapping arcs rebuild a hash index on nearly the same bytes.
And for all arcs ending at j, the best suffix from a position i
has the same successors and the same prices during the fixed pass.
This study removes both repetitions, including the rows used only
to price history positions. The [final theorem](../RCompress/Formats/Deflate/SharedIdentity.lean)
gives **identical bytes**, even under shallow search, collisions,
presets, ties and arbitrary finite repricing schedules.

## Executable schedule

Use absolute positions including any preset. Index the entire byte
sequence once. Retain the stable order of each hash chain. Given an
end cut n, let a be the earliest allowed start for that endpoint.
For the final cut include the direct origin edge, so a may precede
the regular predecessor range.

1. Allocate exactly n−a+1 suffix entries for the fixed pass. Store
   the terminal at n. Visit positions i from n−1 down to a. Use
   the full-input match intervals, clipping every upper length to
   n−i. An empty interval prices no copy. Retain literal priority.
2. Each allowed start s in [a,n] reads its own path from the same
   table. History carries across cuts. The beginning of the block
   affects which path is traced, without changing any subsequent
   row. Train independently on the resulting paths.
3. Each subsequent price pass for that arc uses the original index
   and a private n−s+1 table. Learned tariffs across starts generally
   differ. Sharing a fixed-price optimum across such tariffs would
   lose the proof. [SharedPolicy](../RCompress/Formats/Deflate/SharedPolicy.lean)
   retains the old header as a choice on strict passes and retrains
   all exploratory candidates before comparing wire costs.
4. Send each cut's ordered block menu to the same monotone end-position
   optimizer. Release the shared table after its last start is traced.
   The [writer](../RCompress/Formats/Deflate/SharedWriter.lean) retains
   mixed-block, stored fallback, gzip and preset-aware zlib inversion.

## Why clipping is exact

[StopGraph](../RCompress/Algorithms/StopGraph.lean) defines a logical
prefix using the existing source lists. An edge belongs precisely
when the original edge is legal and its successor does not exceed
the cut. This logical prefix is used in proofs. The executable
[endpoint loop](../RCompress/Algorithms/Endpoint.lean) uses the
original input, absolute positions and a relative suffix table.
It never builds an indexed prefix for every endpoint.

A useful converse of the row certificate is
[SameEnd](../RCompress/Algorithms/SameEnd.lean). For any specified
admissible edge t, give its successor zero price and every other
successor price p(t)+1. A solver optimal for all suffix vectors must
select an edge to this same successor at no greater charge. Thus a
candidate menu independent of suffix prices must already cover every
reachable endpoint with a cheapest representative. A length cap removes
whole successors, so the [restricted row](../RCompress/Algorithms/StopRows.lean)
still minimizes every allowed continuation.

The [suffix certificate](../RCompress/Algorithms/Endpoint.lean)
covers every start in the interval. The [bridge to fresh graphs](../RCompress/Algorithms/Slice.lean)
compares the result with the exact candidate set of a separate
depth-limited search. At depth 32,768 the comparison includes every
admissible DEFLATE parse. These are fixed-tariff optima.

## Why the ties are also identical

Equal scores alone do not determine the next trained tree. The
following refinements are needed to preserve bytes.

* [Closing an index](../RCompress/Algorithms/CloseIndex.lean).
  Full-input hash keys may examine bytes beyond n at positions n−2
  and n−1. Those positions cannot start a copy of length at least
  three. For every position that can, its own key and all prior keys
  are unchanged by closing the input at n.
* [Rebasing](../RCompress/Algorithms/Rebase.lean).
  Removing expired history translates the usable part of each hash
  row by a constant. Older positions are a suffix of that list.
  Taking a depth limit before filtering therefore retains the same
  valid source positions, in the same order, including collisions.
* [Canonical match intervals](../RCompress/Algorithms/CanonicalSpans.lean).
  There is at most one nonempty interval per distance, all lower
  endpoints agree and the order by distance is strict. Equality of
  the admitted distance-length pairs forces equality of the lists.
  [Restriction](../RCompress/Algorithms/Restrict.lean) commutes with
  stable fee sorting and with trimming the already covered lengths.
  These facts give identical menus for both pricing modes in
  [Mirror](../RCompress/Algorithms/Mirror.lean).
* [Matching](../RCompress/Algorithms/Matching.lean) transfers the
  original first-on-tie choice given equal suffix scores. The
  [synchronization proof](../RCompress/Algorithms/Synchronize.lean)
  aligns backward updates, ignores rows earlier than the traced
  start and equates the forward token walks.
* [SharedPaths](../RCompress/Formats/Deflate/SharedPaths.lean) applies
  the result to fixed and arbitrary trained tariffs. [SameMenu](../RCompress/Formats/Deflate/SameMenu.lean)
  carries it through every refit and acceptance decision. The
  two cut graphs then agree as functions including the order of all
  proposals. No assumption about uniqueness of the best price or
  uniqueness of a Huffman optimum is required.

## Work and memory

Let A sum all arc lengths including their retained history, P sum
the target lengths alone and I sum the distances from each endpoint
to its earliest start. With r additional repricing passes the fresh
builder evaluates (1+r)A suffix rows. The shared builder evaluates
I+rP. [SharedBudget](../RCompress/Cost/SharedBudget.lean) proves
I ≤ P ≤ A, so the row count never increases. This says nothing about
how many input bytes every row compares. The full-input matcher
can look past the endpoint before clipping. Each match remains
bounded by 258 bytes. Near a cut this can do more work than the
fresh matcher. The existing [price-ordering model](PriceOrder.md)
is relevant to that trade.

The index holds one source list per position with persistent tails.
This offline implementation indexes the entire preset as well as
the input. A large preset should be trimmed first if counting its
storage against a strict budget. The no-increase theorem above is
about suffix rows. In particular it does not say that including
an arbitrarily long initial preset in the shared index uses fewer
bytes than indexing retained histories. With no preset, every
complete run has one index of N positions. A shared fixed table
can coexist with a dynamic table, for an upper bound of 2(N+1)
simultaneous suffix records compared with N+1 for staged fresh
solves. These ceilings exclude tokens, headers, histories and
runtime representation.

## Evidence

[ReuseStudy](../ReuseStudy.lean) generates [the Canterbury table](Data/Reuse.csv)
and [distribution shifts](Data/ReuseSynthetic.csv). The fresh rows
use the proved identity to reuse the emitted size and the original
cost equations. Their sizes, selected counts, fit counts and position
charges were checked independently against the [earlier results](Data/Blocks.csv)
and [synthetic controls](Data/BlocksSynthetic.csv). Each input has
its own frontier over bytes, selected blocks, fit count, indexed
positions, backward rows and simultaneous table ceiling.

| Width | Span | Fresh indexed | Shared indexed | Fresh rows | Shared rows | Output bytes |
|---:|---:|---:|---:|---:|---:|---:|
| Whole file | 1 | 2,810,784 | 2,810,784 | 5,621,568 | 5,621,568 | 698,828 |
| 32,768 | 1 | 8,232,075 | 2,810,784 | 16,464,150 | 11,042,859 | 698,805 |
| 32,768 | 2 | 15,810,582 | 2,810,784 | 31,621,164 | 18,621,366 | 698,610 |
| 16,384 | 2 | 21,411,217 | 2,810,784 | 42,822,434 | 19,126,577 | 698,746 |
| 8,192 | 4 | 70,759,211 | 2,810,784 | 141,518,422 | 43,079,371 | 698,468 |

All counts use one strict reparse. At width 8,192 and span four
the primary tables account for 13,468,576 rows. The remaining
29,610,795 rows are private reprices. This makes sharing across
equal tariffs a possible next step, conditional on the cost of
finding equal books. None of these counts is a native timing.

## Reproduce and transfer

Use [the corpus protocol](Corpus.md) and the earlier
[raw and wrapper controls](BlockCuts.md). Run from repository root.

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe ReuseStudy | cmp - Research/Data/ReuseSynthetic.csv
lake exe ReuseStudy .research-cache/corpus/*.bin | cmp - Research/Data/Reuse.csv
v=.lake/build/bin/Vectors
for f in .research-cache/corpus/*.bin; do
  "$v" shared-cuts strict deflate 32768 2 16 < "$f" | cmp - "$f.strict.blocks"
done
for f in .research-cache/shifts/{uniform,alphabets,bursts,repeated}; do
  for format in gzip zlib; do
    "$v" shared-cuts strict "$format" 8192 4 16 < "$f" | cmp - "$f.strict.$format"
  done
done
```

All nineteen byte comparisons passed. The [tests](../Checks/SharedSuffix.lean)
also check clipped suffixes at all offsets of short words, single-slot
collisions, long histories and mixed schedules. A future implementation
must keep absolute source order and absolute history limits, take the
depth bound before filtering and clip each interval before reading any
suffix score. A sparse suffix table has a relative base distinct from
the hash origin. Do not reset dictionary state at block boundaries.
