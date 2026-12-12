# Handoff · Five repeat histories suffice for a fixed Zstandard parse

## Question

The encoder has already chosen a sequence of literal counts, actual
match distances and lengths. Can choosing one offset value for each
distance be optimized exactly without enumerating an exponential tree?
**Yes for additive offset prices, with at most five live repeat histories.**
This does not bound the number of possible parses, or include FSE state
in those five histories.

## Semantics

The Lean namespace is `RCompress.Zstd`. `Transition` states the five
possible changes of a repeat history under
[RFC 8878 §§3.1.1.4–3.1.1.5](https://www.rfc-editor.org/rfc/rfc8878.html).
`resolve_iff` relates the executable slot calculation to the relation.
A zero value is invalid and the predecessor case must not yield zero.
`alias_iff` proves the complete inverse set consists of eligible values
1, 2, 3 and actual distance plus 3. Preserve duplicates in the history.

`Executes` relates an initial history, separate literal pool, initial
repeats and decoded sequences to bytes and final repeats. It uses the
declarative LZ relation. The executable uses periodic reconstruction.
`execute_iff` gives soundness and completeness under the output budget.
`Executes.account` counts all literal bytes including the final unused
pool suffix, plus all matches. No entropy decoding is assumed by this
layer. Frame and block size restrictions belong to the outer reader.

### Two explicit interpretation choices

- [Verified erratum 6442](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html)
  corrects the penultimate code in table 18 to 3. The final row of that
  rendering still has 3333 in the third slot. A swap of the first two
  cannot change the third slot. `corrected_tail` proves 1111 there, in
  agreement with the transition prose and the
  [upstream format document](https://github.com/facebook/zstd/blob/dev/doc/zstd_compression_format.md).
- The distance comparison in §3.1.1.4 and dictionary lifetime in §5
  differ at equality from the upstream clarification. `WindowRule.rfc`
  follows strict inequality for previously decoded output and permits
  dictionary references through the window endpoint. `inclusive`
  allows distance equal to the window and retires dictionary access
  at the endpoint. Tests exercise both directions. In each case the
  reference must also exist in the actual available history.

## Derivation

Track an auxiliary triple (A,B,C) initialized to the starting history.
For each requested distance D, keep the triple if D = A, swap the
first two if D = B and differs from A, otherwise push D and drop C.
For any fixed prefix of requests, the actual history must be one of

```text
(A,A,A)  (A,A,B)  (A,B,A)  (A,B,B)  (A,B,C)
```

The key is that duplicate insertion can displace older slots, but
cannot skip B to retain C in a history starting with A,A.
`envelope_step` checks closure for every operation, including the
zero-literal predecessor insertion. `Realizes.within` lifts it to every
assignment. `five_bound` bounds distinct reachable states for any
starting triple, including duplicates. `five_tight` witnesses all five
from initial offsets 1,4,8 and distances 4,1,1,1 with one literal per
request. Supply adequate prior history for those distances in a frame.

### Executable optimization

1. Start with one label for the initial state and zero cost.
2. Expand the aliases of the next request for every live label. Advance
   the auxiliary triple using the requested distance alone.
3. For each of its five possible histories, retain a cheapest candidate
   with that complete state. Preserve the predecessor for traceback.
4. Pick a terminal state or minimize across them. To optimize an existing
   block without modifying a continuation, require its original terminal
   state as `reprice` does.

`assignments_iff` proves exhaustive search complete. Its loose bound is
4ⁿ assignments for n requests. `DP.run_valid` proves each retained label
has a witness with its claimed cost. `DP.run_cover` proves every assignment
is covered by a no-dearer label with the same final state.
`DP.best_optimal` permits a free terminal state. `reprice_spec` proves
minimum additive price for a fixed terminal state and identical byte
execution, including overlap and arbitrary remaining literals.

`DP.run_bound` and `DP.expand_bound` give at most five live labels and
twenty expansions at each request. Duplicate anchor entries can repeat a
label in the baseline but do not increase the bound. The implementation
filters the candidate list separately for each of five slots. In a
constant-cost arithmetic model this is linear in request count with
constant working slots. Recovering the actual values takes linear
traceback storage. A future implementation can use five arrays of compact
backpointers and one preallocated twenty-candidate scratch buffer. Include
initialization and traceback in comparisons.

## Counterexample and rewrite

With initial offsets 1,4,8 and four zero-literal requests at distances
7,8,7,7, the first-alias rule gives values 10,11,1,10. Choosing 10,11,3,2
instead reaches the same final (7,7,8) and uses eight offset extra bits
instead of nine. `lake test` checks byte replay from eight prior bytes
and the terminal state.

More generally, start from (d+1,d,a) and request d twice with no literals.
Using value 3 initially produces (d,d+1,d), allowing the second copy to
use value 2. With value 1 first, the third slot instead contains a.
For d ≥ 5, `pair_context` proves replacement of 1,d+3 by 3,2 preserves
any valid prefix and continuation and strictly saves extra bits.
`pair_saving` gives the saving ⌊log₂(d+3)⌋ − 2. `pair_optimal` proves
local optimality when a differs from d.

**Limit.** Offset extra bits exclude the entropy code itself. A new code
can require a different table or change the reverse FSE state. Use an
expanded state space or exact serialization before claiming a total
wire saving. Reusing this recurrence for data-dependent table prices
without proof would be unsound.

## Small-instance evidence

`lake exe Discovery` compares every terminal state and price against
enumeration for the Cartesian product of literal counts 0,1 and distances
1,2,3,4,5,7,8,9. These are offset requests with history availability
abstracted away. The price per value is the number of extra bits.
First-alias losses compare unrestricted terminal optima.

| Requests | Inputs | Assignments | Total retained labels | Peak labels | Losses |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 0 |
| 1 | 16 | 21 | 19 | 2 | 0 |
| 2 | 256 | 457 | 325 | 3 | 0 |
| 3 | 4096 | 9919 | 5169 | 4 | 0 |
| 4 | 65536 | 215163 | 82541 | 5 | 8 |

All terminal minima agreed. The largest observed first-alias penalty
was one extra bit. The parameterized theorem covers larger offsets.
