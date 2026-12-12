# Handoff · Context-dependent dictionary intervals

[RFC 9841 §3.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-3.1)
puts the dictionary selected by the literal context first, then takes
the others in declaration order. The straightforward implementation
erases a list entry, prepends it and linearly subtracts capacities. This
study factors the permutation out of the data structure and prices the
result. The code is in `RCompress.Shared.Routing`.

## Coordinate transform

Fix the base word length n. Let Cᵢ be the capacity of combination i,
the number of length-n words times its number of transformations.
Let Sᵢ be the sum of earlier capacities. Allocate one sorted row of
pairs (Sᵢ, dictionary reference). Duplicate starts are legal. A zero
depth or a zero transform count contributes no IDs. The combinations
themselves need not be unique.

For preferred entry i write A = Sᵢ and C = Cᵢ. Moving its interval to
the front changes the coordinates of a query x as follows.

| Range in preferred order | Original coordinate | Preferred-first action |
|---|---:|---|
| 0 ≤ x < C | A + x | Return dictionary i at local ID x |
| C ≤ x < C + A | x − C | Search entries strictly before i |
| C + A ≤ x | x | Search entries strictly after i |

The suffix retains its coordinate because both orders skip A + C.
`lookup_append` proves decomposition by prefix mass. `flip`,
`mapped` and `range` prove that the translation preserves results
and range membership, including IDs beyond the last word. The first
candidate, `remap`, translates then searches the whole row. The
second, `focus`, uses the action column above and avoids a second
lookup on preferred hits.

## Search and integration

Use a half-open index range. At each step examine the first start in
the right half. Descend left on strict less-than, otherwise right.
Ties must go right to skip zero-capacity entries. The final cell
performs the checked mixed-radix lookup, including rejection beyond
capacity. The empty row rejects immediately. `View.take` and
`View.drop` establish subarray offsets. `at_index` proves the result
on any valid view given at most 2^fuel entries. `reads` bounds cell
reads by fuel + 1. Choose six for up to 64 entries. Both variants
use at most eight reads including the preferred entry. With no
preference, search the base row in at most seven. A preferred hit
takes exactly one. These counts exclude outer row selection, context
map access and the dictionary lookup itself.

The `Decision` model counts binary threshold outcomes with one
dictionary name per leaf. Naming all 64 distinct possibilities requires
height at least six. This is a bound for binary decisions in the
full row with all entries reachable. It does not establish optimality
of storage, expected reads, preference handling or SIMD alternatives.

`resources` bounds the 28 rows at 28m cells, at most 1,792. Each
cumulative mass is below 2²⁹ by the
[dictionary validity bounds](SharedDictionary.md). Use the theorem
before narrowing a representation. Query IDs can be much wider.
Avoid overflow on invalid IDs by checking the ranges first. Prefix
sums are a single pass per length. A cell holds a start and a
reference, not the payload. A table per context would take up to
114,688 cells at 64 contexts.

`resolve_iff` connects the result to the inductive static-word
relation. `indexedCopy_eq` preserves budget checks, dictionary spill,
history and cache semantics. `Prepared` carries a validated size bound
and a proof that the index matches the immutable source. Prepare it
once, then use `Prepared.decode` across streams. `Prepared.exact`
proves acceptance and rejection under the same output credit as
`Brotli.decode`. The execution function is a parameter of the original
termination proof. No second implementation of the command loop is
needed. `decoder_eq` also covers manually constructed oversized source
lists by using the reference path. A validated file never needs this
fallback.

## Price model and counterexample

One read is one logical dictionary-cell visit. Linear lookup is given
the preferred list for free. A private, preordered binary row is also
priced. Ignore array bounds tests, offset arithmetic, dictionary fetch
and transformation costs. The model charges one unit per initialized
cell and one per read. A trace processed B times costs

```text
slots × setup + B × reads × price.
```

`break_even` proves the strict advantage condition over linear lookup.
For one shared index charge 28m slots. For private rows charge 28m²
slots when m different preferences occur. Tuned dispatch uses the shared
table and one decision slot per preference, with trace counts already
known. Index storage counts are abstract slots. Omitted training costs
can reverse a tuned result. `best_per_context` proves minimum reads
for this separable two-route assignment. `Layout.frontier_iff`
specifies nondominance in slots and total modeled work.

Eliminating the preferred cell does not always reduce comparisons.
With six entries each of capacity two, preference 5 and ID 8,
`bigger_search_cheaper` proves that `focus` uses five reads while
`remap` uses four. The reduced range of five entries changes which
leaves are deeper. The crossover is real in the read model. Hardware
prediction, data locality and workload drift are untested.

## Reproduce

`lake exe Routes` exercises all dense group sizes 1–64 and additional
traces at length four. It checks the returned bytes or rejection and
the read ceilings on all 218,304 requests. Each dense dictionary has
two distinct words. Sparse keeps only indices divisible by seven.
Skew gives entry zero 128 words. General traces query every word plus
two out-of-range IDs for every preference. Preferred and last use
128 repeated requests per preference. The mixed trace uses ID 8 at
preference 5 and ID 0 elsewhere. Invalid queries use the exact end,
one beyond it and 2⁶³.

| Trace | Requests | Linear | Focus | Remap | Tuned | Private | Frontier B=1 | Frontier B=128 |
|---|---:|---:|---:|---:|---:|---:|---|---|
| Dense 4 | 40 | 112 | 104 | 160 | 104 | 120 | L | L F |
| Dense 64 | 8,320 | 274,432 | 60,064 | 66,560 | 60,064 | 58,240 | L F | L F P |
| Mixed 6 | 768 | 1,280 | 1,280 | 3,456 | 1,152 | 2,432 | L | L T |
| Sparse 64 | 1,408 | 49,792 | 9,988 | 11,264 | 9,988 | 9,856 | L F | L F |
| Skew 64 | 16,384 | 290,434 | 108,574 | 131,072 | 108,574 | 114,688 | L F | L F |
| Preferred 64 | 8,192 | 8,192 | 8,192 | 65,536 | 8,192 | 57,344 | L | L |
| Last 64 | 8,192 | 524,288 | 57,472 | 65,536 | 57,472 | 57,344 | L F | L F |

L, F, T and P denote linear, focus, tuned and private. The middle
columns report reads in one trace, excluding setup. The frontiers
include setup. A production choice would require workload-specific
information beyond these counts.

`lake test` covers contexts 0–63 and lengths 4–31 on a custom file,
including overflow into built-in entries. The [corpus
protocol](Corpus.md#brotli) passed again on all 44 full files with
`unbr-indexed`. In the [shared protocol](Corpus.md#shared-brotli),
use `unbr-indexed-dict "$f.shared" LIMIT` on each of the 11 reference
streams and 11 crossing streams. All 22 matched the prescribed bytes.
