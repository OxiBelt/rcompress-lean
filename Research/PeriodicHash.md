# Periodic XXH64 with an exact cache frontier

When an upstream computation already describes output by
a pair (distance d, length n), checksum emission can destroy
the advantage of the [symbolic command](DictionaryFrames.md).
This study computes the checksum from the seed, without a
regenerated output buffer. It also gives an exact tradeoff
between retained words and reads from that seed. It applies to
the zero-seed XXH64 in
[RFC 8878 §3.1.1](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1).
It does not remove the need to verify a match against any
independently supplied input.

## Two schedules

A full stripe contains four little-endian words. Each updates
one of four lanes. A residual suffix of fewer than 32 bytes
uses the serial finalization rule. `XXH.Periodic.fragment`
indexes the given dictionary array from |D| − d with offsets
reduced modulo d. `all` relates this addressing function to
the independently defined periodic expansion, and `stripe_eq`
isolates the four accesses.

1. `evaluate` executes the stripes on word lookups and builds
   the last 0…31 bytes directly. `groups` proves the independent
   stripe relation. `exact64` proves equality with the hash of
   the entire expansion.
2. `fast` also looks up the suffix's complete words, applying
   their distinct serial mixing rule. `flush_eq` moves all
   such steps into the lookup schedule. `fast_eq` proves
   equality of all 64 bits for arbitrary n and positive d.
   The final residual takes at most seven source bytes.
   For an actual history reference require d ≤ |D| as well.

`Echo.checked` uses the second schedule. The frame emitter
does not serialize the already provisioned dictionary.
`Echo.issued` proves the exact correspondence to the paired
writer including failure. `Echo.exactPackets` transfers byte
counts, both window rules, arbitrary packet splits and the
exact output credit threshold to this implementation.

## Why phases repeat

Let w be a stride and p = d / gcd(d,w).
`LZ.Exchange.phase_iff` proves

    iw ≡ jw mod d    iff    i ≡ j mod p.

The reverse implication uses the common multiple wp. The
forward implication divides the difference by the gcd and
cancels the resulting coprime factor. For word width w = 8,
the requested keys are precisely 0,1,…,p−1 cyclically.
Different keys may give equal values for particular data.
The model identifies keys by starting offset, without inspecting
the bytes for extra coincidences. `agrees` proves that a table
of the first K words indexed by these normalized keys, with a
direct gather on a miss, gives exactly the requested word.
This is independent of the replacement analysis.

## Optimum for every capacity

Set N = floor(n/8), the number of complete words. Allow
capacity K, initially empty. Immediately before request i the
available keys form C(i). Require |C(i)| ≤ K and

    C(i+1) ⊆ C(i) ∪ {i mod p}.

A hit means the key was present before servicing i. The
`PhaseCache.Legal` relation permits arbitrary eviction, bypass,
and future knowledge. It permits no new unrelated key or
unpaid prefetch. A miss costs one gathered word. For any
policy the first min(p,N) requests are compulsory misses.

In an aligned block of at most p requests all keys are
different. Any hit must be present at block start because
none of the earlier requests of that block could have loaded
it. `Legal.initial` and `Legal.subset` prove this by following
membership backwards. `Legal.limit` counts the distinct
positions, giving an upper bound min(K, block length).

Write M = max(0,N − p). The exact maximum number of saved
word constructions is

    H = floor(M/p) min(K,p) + min(K, M mod p).

`Legal.upper` partitions the suffix after the first cycle
into full blocks and a possible partial block. Keeping the
first min(K,p) keys permanently reaches this bound even for
the partial block. `economical` shrinks the allocation to
B = min(K,p,M) without losing a hit. No speculative preload
of a key used just once is required. `best` proves feasibility
and optimality against any legal trace.

`cover` and `frontier` prove that **all** nondominated
(capacity, saved constructions) pairs are attained for
capacities 0 through min(p,M). The benefit increases strictly
through that point and then saturates at N − min(p,N).
These statements concern the actual two criteria, with no
choice of scalar weights. `thrash` gives a negative result.
For K < p, retaining the last K requests gives zero hits,
including after warm-up. The stored keys are distinct
(`unique`). This is the behavior of mandatory insertion
with least-recently-used eviction in this regime.

## Relating the price to the code

The executable precomputes B entries, then probes for every
word. Those first B table hits are prepaid. `account` proves
that the build cost plus bypass count equals N − H. The
demand trace expands each stripe into four consecutive indices
and includes the residual whole words. `demand_eq` reduces it
to exactly [0,N). Each table entry contains eight data bytes.
`bypass` characterizes the array misses, `saves` proves that
source-byte traffic is

    8 (N − H) + n mod 8 = n − 8 H,

and `unbeatable` compares it to any legal word cache of
capacity K. `footprint` bounds retained data slots by
min(K,d,N) and the residual length by seven. The representation
has construction temporaries too. The mathematical bounds
concern logical word slots and source reads. The Lean table
constructor uses O(B) intermediate list storage, with constant
size fragments per constructed word. The preexisting dictionary
is an array. Converting it from a list adds a separate linear
pass and allocation.

There are still N word probes and mixes in the full-word
schedule, plus finalization, so fixed-width work remains O(n)
and auxiliary space O(B+1). Neither a table access nor its
initialization is free on hardware. The optimum excludes
reuse between partially overlapping words, arbitrary register
arithmetic to synthesize words, and caching more general
subexpressions. The seed array and running accumulators are
outside the slot budget.

## Evidence

`StripeStudy.offline` works backwards from the last request.
For every subset of at most K keys it tries **all** next
subsets of the old contents plus the current key. The score
is the current hit bit plus the best suffix. The initial
answer uses the empty set. This oracle does not rely on the
partition argument. Its cost is O(N 4^p) with O(2^p) state
storage for small bit masks. The 868 problems span p = 1…7,
K = 0…p+2 and N = 0…3p+3. All agreed. In 287 problems
pinning strictly improves on the zero-hit recent policy with
K < p.

The 65112 short hash comparisons use a growing output array,
reading a byte at distance d per step. Both schedules give
the independently hashed output. Eight dictionary frames
under eight cache budgets agree byte for byte with the
[reference pairs](Data/EchoPairs.csv), including their
trailers. Seven construction controls fail as required.

[All 300 frontier points](Data/StripeFrontiers.csv) are
separate for each length and distance. The lookup-hit column
includes prepaid entries. For example

| n | d | period | slots | source bytes | final residual |
|---:|---:|---:|---:|---:|---:|
| 131072 | 17 | 17 | 0 | 131072 | 0 |
| 131072 | 17 | 17 | 16 | 7832 | 0 |
| 131072 | 17 | 17 | 17 | 136 | 0 |
| 131072 | 64 | 8 | 8 | 64 | 0 |
| 131071 | 24 | 3 | 3 | 31 | 7 |
| 131072 | 131073 | 131073 | 0 | 131072 | 0 |

At d = 17, reading 136 source bytes still exceeds the 17
distinct bytes available in one period. This is a reason to
study subword synthesis or rotations as a separate model.
At d = 131073, no key repeats in the given workload. Even a
large array budget should leave the table empty.

```bash
set -euo pipefail
lake build StripeStudy EchoStudy
lake exe EchoStudy --vectors .lake/echo-pairs | cmp - Research/Data/EchoPairs.csv
lake exe StripeStudy --oracle | grep '868 offline traces, 287 strict gains over LRU, 65112 short hashes'
lake exe StripeStudy --frames .lake/echo-pairs | grep '64 frame comparisons, 7 refusals'
lake exe StripeStudy --frontier | cmp - Research/Data/StripeFrontiers.csv
```

## Handoff

Choose the slot budget for the intended latency and memory
limits, then truncate it to the useful range **before**
allocation. Keep the underlying dictionary immutable during
the command. Use a phase counter with wraparound if division
is expensive, preserving the same sequence of indices. Make
miss computation lazy. The suffix words use the serial
finalization expression even when the word itself is cached.
Hash only the regenerated data, with the original length
added once. In a native study compare setup, probes,
source traffic, arithmetic, and optional checksum omission
separately. These results contain no native timing claim.
