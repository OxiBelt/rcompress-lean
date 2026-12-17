# The minimum fixed-size state for a capped value curve

For a maximum requested edit budget C, the
[cumulative characterization](Saturated.md) identifies
each possible function on queries 0…C with a weakly
decreasing six-tuple in 0…C. Every such tuple occurs
even among lists of length at most C. Here the
observer receives one label and the requested budget.
It has no separately retained information about the
input. Reconstructing the allocation positions is a
different problem.

## Exact capacity

Write V(n,d) for the number of weakly decreasing
tuples of length d with leading value at most n.
There is one empty tuple. With leading digit x,
there are V(x,d−1) completions. Thus

    V(n,d) = binomial(n+d,d).

[StairCount](../RCompress/Core/StairCount.lean)
defines the multiplicative recurrence and proves
Pascal’s rule, exact division and the six-layer
product directly in natural arithmetic.
[StairBinomial](../RCompress/Core/StairBinomial.lean)
also proves the binomial identity against the pinned
mathlib `Nat.choose` and independently derives the
six-layer product from descending factorials.
The root library imports both proofs. An executable
that needs just the recurrence imports StairCount.

To see why the division is exact, fix column d and
assume (n+1)V(n+1,d) = (n+d+1)V(n,d) throughout it.
This holds at d = 0. Induct along n to prove
(n+d+1)V(n,d) = (d+1)V(n,d+1). At the successor,
the dividend factors as
(d+1)(V(n+1,d) + V(n,d+1)) by the column assumption
and the preceding product. This proves the next
entry without a divisibility oracle. Multiplying
the desired next column assumption by d+1 reduces
it to the established products and the previous
column. Cancellation is valid because d+1 is positive.
The same factorization gives Pascal’s rule.

[StairOptimal](../RCompress/Cost/StairOptimal.lean)
proves a lower bound of V(C,6) labels for every such
query scheme. It injects the entire number range into
the competitor’s state set by realizing each label as
a list of actual allowed benefits. This is an
information bound over the benefit alphabet. It does
not model auxiliary facts about how a particular
file was generated.

[The construction](../RCompress/Algorithms/StairLayers.lean)
attains the bound. The required number of bits is
zero for one state and otherwise
`1 + floor(log₂(V(C,6)−1))`. For example, C = 5
gives 462 states. C = 4862 gives
18426048264474788224 states and fits a 64-bit label.
Six independent fields would take 78 bits at that
cap. At 4863 a single 64-bit label cannot suffice.

## Rank and inverse

Let B(x,d) be zero for x = 0 and V(x−1,d+1) otherwise.
This is the first rank of a tuple starting with x
and having d further digits. [StairPart](../RCompress/Core/StairPart.lean)
proves B(x+1,d) = B(x,d) + V(x,d).
Add B(x,d) to the tail rank to encode. To decode
a valid rank r, find the unique x with

    B(x,d) ≤ r < B(x+1,d).

Subtract B(x,d) and use x as the next maximum.
[StairSearch](../RCompress/Algorithms/StairSearch.lean)
uses an inclusive binary search. The proved number
of probes at one level is at most floor(log₂(max(1,2n))).
[StairDecode](../RCompress/Algorithms/StairDecode.lean)
proves both inverses, the order constraints, the digit
count and a bound of six times that many probes for
the six counters. Each coefficient evaluation uses at
most six recurrence steps. This gives a compact
storage option with real decoding work. Storing six
ordinary counts can be preferable on a hot path.

Require 0 ≤ r < V(C,6) before using the inverse.
The Lean decoder is total on larger inputs but gives
no encoding contract there. Index and cap fields are
natural numbers. Choose a width and a checked external
byte order when serializing a label. This experiment
does not change any compressed file format.

## The intermediate product matters

The direct recurrence forms a coefficient by multiplying
and then dividing. For n = 4862 at the sixth step, its
numerator is 110556289586848729344, which exceeds
2^64. Dividing the previous value exactly before
multiplication is also unsafe if it discards a remainder.
[StairMultiply](../RCompress/Core/StairMultiply.lean)
uses the integer identity

    floor(mv/t) = m floor(v/t) + floor(m (v mod t)/t).

Here m = n+d+1, t = d+1 and 0 ≤ d < 6.
The second numerator is at most 5(C+6).
The first product and their final sum are bounded
by V(C,6). Use the split version `Stair.small` for
bounded-word evaluation. It is verified equal to the
unbounded definition `Stair.volume`. The rank and
binary search call the split version for their offsets.
[StairLimits](../RCompress/Cost/StairLimits.lean)
certifies both product bounds and the maximum cap at
each listed width.

| Bits | Largest C | Bits | Largest C | Bits | Largest C |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 16 | 15 | 24 | 44 |
| 32 | 117 | 40 | 300 | 48 | 762 |
| 64 | 4862 | 96 | 196197 | 128 | 7910339 |

The proof bounds these arithmetic expressions under the
specified cap limits. A complete fixed-width implementation
would also need checked conversion, shift, midpoint and
buffer arithmetic. The state size omits the shared cap,
a framing convention and working registers.

## Replay

The [oracle](Data/StairCheck.txt) enumerated every
legal tuple for C = 0…15 in lexicographic order
independently of binomial coefficients. All 170544
ranks agreed with the ordinal, reconstructed correctly
and matched the original histogram on 2408934 queries.
[Boundary data](Data/StairData.csv) check 257
equally spaced ranks including the endpoints for each
listed budget, and compare observed search probes against
the theorem. The naive product is included to make the
overflow issue reproducible. No hardware timing is implied.

```bash
set -eo pipefail
lake build StairStudy
lake exe StairStudy --oracle | cmp - Research/Data/StairCheck.txt
lake exe StairStudy | cmp - Research/Data/StairData.csv
```

The binomial proof uses
`Mathlib.Data.Nat.Choose.Basic` from the pinned dependency.

### Keeping the proof dependency local

The first build linked the transitive mathlib import into the
older study binaries. Their shared executable directory grew to
8.7 GiB in this workspace. The import also reserved the identifier
`alias` used by the flag study. A trial local rename resolved
the parser issue but left the link cost unchanged.

The final organization puts the previous import list in
[StudyBase](../RCompress/StudyBase.lean). Sixty-one former
root-importing executables depend on that smaller list directly.
The flag study keeps its original local name. The complete
[RCompress root](../RCompress.lean) imports the base and the
binomial proof modules. The test and audit roots still import
RCompress. All research files remain covered by the same audit
and fresh kernel replay. The split is a build dependency choice,
with no changes to the 61 experiments or their output contracts.
