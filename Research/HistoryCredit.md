# The minimum history for a known LZ parse

A fixed parse may admit a much smaller history than its
source dictionary. Length and information are separate
questions. Which contiguous suffix suffices? Within it,
which bytes actually influence the output? The answers
also give a criterion for reusing a compressed field with
a different history.

## Three scalar requirements

In `LZ.Credit` associate the triple (s,w,n) with a token
string. Here s is its minimum entering history length,
w its maximum backward distance, and n its total output
length. A literal has (0,0,1), and a copy of length l at
distance d has (d,d,l). Concatenating A with B gives

    s = max(sA, max(0,sB−nA))
    w = max(wA,wB)
    n = nA+nB.

`assoc`, `left`, `right` and `append` prove the monoid
laws and the fold result. `possible` and `admitted` prove
that expansion exists exactly when the token kinds and
length fields are legal, distances positive, initial
history and window satisfy the bounds and output credit
covers n. Validity and output size are independent of
the stored history values. A split pass needs one triple
and the independent token-validity result per segment.
The serial estimator takes linear work in the token count
and retains three natural numbers.

`transfer` proves sufficiency of identical suffixes of
length s, even for histories of different lengths.
`oldest` identifies an output position equal to the
oldest required byte whenever s > 0. The selected
position depends only on the tokens. Its proof requires
positive token sizes. The rejected unrestricted statement
would have to supply an index inside a zero-byte output
for a single positive-distance, zero-length token.
Such a token is outside the legal parse relation.

## Gaps within a suffix

Count dictionary positions backwards, starting at zero
for its last byte. A copy at distance d and length l
after b emitted bytes directly touches exactly the interval

    [max(0,d−b−l), max(0,d−b)).

An overlapping copy contributes each external source
position at most once within that token. The remaining
reads come from already generated data.

`Reads` and `Touches` specify the indices independently
by shifting the origin at every token boundary. For a
single copy, `equalCopy` uses the first period to show
necessity and the periodic expansion to show sufficiency.
`shift` accounts for the equal previous output when
comparing two executions. The full result `iff_same`
states that **two legal expansions are identical exactly
when every touched history position has equal content**.
The two histories and policies can differ. `same_iff`
combines this criterion with the history length check.

`indices` builds a sorted set of these positions.
`region_iff`, `mark_iff` and `membership` prove exact
correspondence. `unique` and `space` bound distinct
addresses by the contiguous requirement. The bounded
`plan` stops when b reaches the window W. At this point
no further token can reach an initial dictionary byte.
`budget` proves that it examines at most min(T,W)
tokens and inserts at most W candidate addresses,
including repetitions. Under a balanced-tree cost model
this is O(min(T,W) + W log(W+2)) work with O(W) total
workspace. Use the actual marked count for closer pricing.
`extract` reads only the selected addresses of a supplied
array. `extract_eq` proves agreement with reference packing
from the full reversed list.

## Exact information requirement

Let m be the number of distinct touched positions.
`pack` emits the corresponding bytes in increasing order
of their backward indices. The parse determines that order,
so no explicit index list is required in the packed value.
`inflate` constructs an s-byte surrogate history with all
other bytes zero. `restore` and `exactly` certify recovery.

For any m-byte word, scatter its values into those
positions. `onto` proves that extraction gives back the
same word. `word_live` and `separates` turn all 2^(8m)
such choices into pairwise distinct output classes. An
encoder of a finite state sufficient to reconstruct the
whole output for this fixed parse therefore needs at least
that many states (`minimum`). `attained` realizes the bound
using 8m bits, including m = 0. The lower bound grants the
parse, policy and s to both parties for free. It assumes
there is no other observation of the original history.
It does not rule out shorter descriptions of a particular
history, average-case coding, shared external data, or
changing the parse.

This packing is an internal representation. A zlib stream
with FDICT still has an identifier for its **full** dictionary.
Substituting a zero-filled history can change that field.
Preserve the original binding when validating an input.
For a new transmission derive a matching identifier and
make the same surrogate available at the receiving end.
No standard wire format is extended by this experiment.

## Evidence

`CreditStudy` independently traces every source address
through bytewise, growing-buffer replay. For 1286 two-token
parses it enumerated 22651 binary histories, including all
lengths 0…5. In each case the number of distinct packed
values and distinct outputs equaled 2^m. The run checked
7716 windows and restoration after dropping or changing
the oldest required byte. The [synthetic examples](Data/SeedSynthetic.csv)
include a three-byte match reaching back 1792 bytes. The
contiguous requirement is 1792 but only three byte values
are necessary.

In the [file experiment](Data/SeedCorpus.csv) take each
[Canterbury file](Corpus.md) as an independent workload.
Use the first floor(n/2) bytes as preset and the rest as
the target. The Lean greedy parser uses 65536 slots and
depth 16. All targets were recovered after surrogate
reconstruction. The 11 parses total 216039 tokens for
1405395 target bytes. The planner examined 37643 tokens
and generated 43428 candidate addresses. Across the files

| History representation | Value bytes |
|---|---:|
| Supplied prefixes | 1405389 |
| Minimum contiguous suffixes | 223572 |
| Exact distinct values | 37230 |

The byte counts exclude the tokens, addressing structure,
array overhead and any cost of distributing a matching
dictionary. They are not compressed payload sizes.
Rebuilding the surrogate still requires s byte positions.
A directly indexed view can trade memory for lookup work.

```bash
set -euo pipefail
lake build CreditStudy
lake exe CreditStudy --oracle | grep '1286 parses, 22651 histories, 7716 window checks'
lake exe CreditStudy | cmp - Research/Data/SeedSynthetic.csv
.lake/build/bin/CreditStudy .research-cache/corpus/*.bin | cmp - Research/Data/SeedCorpus.csv
```

## Handoff

Validate distances and lengths before using arithmetic
on fixed-width implementation indices. Accumulate sizes
without overflow. Process the parse once for the triple,
or reduce segment summaries in order. Use the bounded
marking pass for data extraction. Position zero is the
last prior byte. Keep that convention consistent when
building the surrogate and when comparing a proposed
replacement history.
