# How much state does the small-parse guard need?

An online parser can accumulate the [eligibility test](FixedCutoffs.md)
before it knows the starting phase of a candidate block. A later
optimizer may consider all eight phases. What is the smallest
summary that permits arbitrary more tokens and a query at any
phase? The answer for this exact decision rule is **746 states**.
A ten-bit label suffices. A nine-bit label cannot do it, even
when every query concerns a valid parse from one common preset.

This concerns the particular conservative predicate used to
skip training. It does not give a lower bound for every possible
sound filter. A filter returning false everywhere needs no state
and would train on every input.

## Machine and observations

For a token prefix define n as the token count, a as the total
seven/eight/ten-bit allowance and r as the fixed size plus seven,
modulo eight, starting at bit zero. Thus r starts at one.
A low literal adds (1,7,0), a high literal (1,8,1) and a copy
(1,10,f), where f is the fixed token length modulo eight.
[GuardForm](../RCompress/Algorithms/GuardForm.lean)
proves that accumulation composes by addition, with modular
reduction on the last component. The answer for starting
position p is

    (n ≤ 9 and a ≤ 88) or a ≤ 80 + ((r+p) mod 8).

Two summaries are equivalent when all token suffixes and
all p give equal answers. The basic reachable domain is
7n ≤ a ≤ 10n, a ≠ 10n−1 and r < 8. With u = a−7n < 3
there is the additional constraint u ≤ n and r = 1+u.
Each high literal contributes one unit of u, each copy
three. At u < 3 there can be no copy.

These are necessary and sufficient conditions.
[GuardWitness](../RCompress/Algorithms/GuardWitness.lean)
uses floor(u/3) copies and u mod 3 high literals, filling
the remaining slots with low literals. The missing discount
of one from 10n excludes the only obstruction to fitting
these counts. If a copy occurs, one distance can be adjusted
to obtain any phase. Use lengths three and distances from
1, 5, 9, 17, 33, 65, 129, 257. [GuardSymbols](../RCompress/Algorithms/GuardSymbols.lean)
maps every token onto one of ten representatives with the
same effect. [GuardSafe](../RCompress/Cost/GuardSafe.lean)
gives an expansion from *any* initial history of length at
least 257, including concatenations of these representative
prefixes and continuations.

## Classification by future behavior

Call a summary variable if a ≤ 87 and u ≤ 17.
[GuardClass](../RCompress/Algorithms/GuardClass.lean)
predicts every possible future observation from just one
of four forms.

1. Outside this region, reject forever when n > 9 or
   a > 88. Otherwise store the number 9−n and whether
   any literal has been seen. Accept shorter suffixes.
   At exactly that length accept if the full parse has
   a literal. Reject longer suffixes. A tenth token can
   no longer reach the allowance, even at the best phase.
2. Inside the variable region, keep (n,a,r) when n ≤ 8
   and the discount 10n−a is at most nine. The special
   allowance at token nine can still matter.
3. In the remaining variable region, keep just (a,r).
   At n = 9 the override is redundant here. If n < 9
   and the discount already reaches ten, all extensions
   of length through nine have allowance at most 80.

The first step yields two forms, a rejecting sink and a
countdown. These rules preserve all suffixes. To see
why no further mergers are possible, append k low
literals to a variable summary, using

    k = max(10−n, floor((87−a)/7))

with truncated subtraction. The result has at least ten
tokens and allowance 81…87. Vary p from zero through
seven. The passing phases form a nonempty proper cyclic
interval. Its falling edge gives r and its size gives a,
after undoing the known increment. [GuardMask](../RCompress/Cost/GuardMask.lean)
and [GuardVariable](../RCompress/Cost/GuardVariable.lean)
prove these claims. A different count that matters is
separated by extending the shorter prefix to nine tokens
at an allowance 81…88, then choosing a phase where the
longer prefix fails. For the countdown states use low
literals to distinguish different remaining lengths, then
copies to test whether a literal has already occurred.
[GuardExact](../RCompress/Cost/GuardExact.lean) proves the
biconditional.

## Numbering and optimality

| Class | Forced phase or constant response | All eight phases | Total labels |
|---|---:|---:|---:|
| Rejecting | 1 | 0 | 1 |
| Countdown | 6 | 0 | 6 |
| Variable retaining n | 9 | 45 rows | 369 |
| Variable omitting n | 10 | 45 rows | 370 |

[GuardRank](../RCompress/Algorithms/GuardRank.lean)
numbers these families consecutively. For the short
full-phase rows, group by n and within n use the
discount 10n−a. The following values survive.

| n | Discounts |
|---:|---|
| 1 | 0 |
| 2 | 0, 2…3 |
| 3 | 0, 2…6 |
| 4, 5 | 0, 2…9 |
| 6 | 2…9 |
| 7 | 4…9 |
| 8 | 7…9 |

For full-phase rows omitting n use a in 38…40, 45…50
or 52…87. The ten forced phases for this family have
a in 28…30, 35…37, 42…44 or 51. In the short family
u < 3 supplies nine forced phases at counts zero through
three. Countdowns use one state at zero remaining,
two each at one and two, and one at three.

[GuardCoverage](../RCompress/Cost/GuardCoverage.lean)
checks all 746 inverse images and all 1976 bounded
coordinates from the previous study by kernel reduction.
Lengths above twelve collapse analytically. Every label
is reachable. Equality of labels is equivalent to
agreement on all continuations. [GuardLower](../RCompress/Cost/GuardLower.lean)
shows any numbering of prefixes from which a later
procedure could answer the query must be injective on
the representatives. That procedure may even see
the whole remaining list. It gets no separate
prefix-dependent information. Count any separately
retained length or phase as part of the summary.

## Executable table and comparison

[GuardEngine](../RCompress/Algorithms/GuardEngine.lean)
updates a label by taking the representative, applying
the symbol and ranking again. This is independent of the
representative by stability of equivalence under all
common suffixes. [GuardTable](../RCompress/Algorithms/GuardTable.lean)
precomputes ten successors per label and an eight-bit
acceptance mask. `Residual.table ts pos` agrees with
`Screen.quick pos ts` on **all** inputs. The bounded
loop can reject after inspecting twelve tokens and
observing another list cell. Longer continuations
cannot restore acceptance.

The numerical comparison is 7460 destinations at ten
bits and 746 masks at eight bits, totaling **10071
logical bytes** when densely packed. Sixteen-bit slots
would use 15666 bytes including masks. The Lean vectors
have their own representation. This price excludes
lookup code, symbol classification, storage overhead and
the cost of constructing tables. One direct-index lookup
per token can still involve dependent memory operations.
Compare it with the direct arithmetic formula, especially
on a short input.

[GuardStudy](../GuardStudy.lean) uses actual fixed
emission lengths for the transitions. It expands the
prefix graph through twelve tokens and interns pairs
of output and the ten ordered successor classes from
the end backwards. For unknown phase it checks a bijection
with the analytic labels. Every reachable summary in the
bounded graph is exercised at eight positions and all
ten transitions. The [results](Data/GuardClasses.csv)
record 1628 summaries and 29304 checks. Fixing the
starting phase in advance gives 609 classes in each
of the eight separate searches. That last count is
an executable result here. Zero table checks in those
rows means the unknown-phase table is not used for
the smaller partition.

```bash
set -eo pipefail
lake exe GuardStudy | cmp - Research/Data/GuardClasses.csv
```

The classification can be used wherever the same evolving
parse feeds several position-dependent prices. If the
actual objective needs different answers, the equivalence
and lower bound must be revisited.
