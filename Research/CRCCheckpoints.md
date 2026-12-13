# Reversible CRC coefficient checkpoints

A [symbolic copy](CRCCopy.md) uses a coefficient F(d,n)
indexed by distance and requested length. For a whole DEFLATE
copy use 3 ≤ n ≤ 258. Computing internal prefix states can also
require n = 1 or 2. We study both domains, including a zero
length identity in the latter. The distance can be any positive
integer. The source availability proof is still required.

## Arithmetic progression

Write M(j) for the image of the CRC identity word after j bytes
of displacement. Store M(0)…M(N) once, where N is the maximum
length. Write n = r+dq, 0 ≤ r < d. The coefficient along this
residue class is

    C(0) = M(r)
    C(q+1) = C(q) XOR M(r+d(q+1)).

`CRC.Pivot.fromFactor` and `extend` prove the connection and
recurrence. An anchor C(a) and the shared displacement table
recover C(q) by XORing entries from min(a,q)+1 to max(a,q).
Read the entry at byte displacement r + d·i for each such i.
`path` shows that the XOR of the intervening terms is the
difference between the endpoints. `patched` proves the same
routine works from either side. A later checkpoint is as useful
as an earlier one at the same distance. The operation count
is one anchor or base read and |q−a| more reads and XORs.
This is setup for the final 32-step product. It excludes the
prefix-state loads and the product itself.

## Exact placement

Define an independent coverage constraint for a single row.
Queries are the integers in [lo,stop). A base at zero is
always free. Each additional anchor a can serve queries from
a−b through a+f, with b backward and f forward steps allowed.
Set

    S = max(lo,f+1)
    W = b+1+f
    K = ceil(max(0,stop−S) / W).

The base covers the initial interval. Each other anchor
covers at most W of the remaining integers, even with
arbitrary overlaps and anchors outside the queried range.
`Pivot.Grid.minimum` proves this by containing the distinct
query positions in a flattened list of intervals. A construction
attains K. For query q ≥ S use slot j = floor((q−S)/W), with

    anchor(j) = min(S + Wj + b, stop−1).

`index`, `placed`, `found` and `optimal` establish slot bounds,
validity of every selected anchor, coverage and minimality.
The clipped last point avoids a reference beyond N. A strict
one-sided baseline uses b = 0. The bidirectional candidate
uses b = f. Both guarantee at most f extra XORs.

`Plan.row` turns a length domain [first,N] into a quotient
interval using two ceilings. `covers` proves exact membership,
including empty rows. Distances greater than D = floor(N/(f+1))
cannot require a paid entry (`needed`). In `CRCMatrix`,
`prepare` builds the shared table and a nested array of
residue tables through D. `query_eq` proves successful
reconstruction for every admitted length. `hybrid_eq` uses
the logarithmic builder outside the provisioned interval.
`correct` preserves the prefix checksum interface for every
positive distance. The same plan must describe the cache
during both construction and lookup.

## A workload frontier

`Suits` quantifies over arbitrary assignments of checkpoints
to the rows. The cost is their total number. `lower` and
`achieved` prove minimality for each choice of limits.
`bill_eq` connects this total to the actual array sizes.
The storage model requires individual checkpoints in their
own rows and always includes the common M table. It excludes
alternative linear combinations, sharing across rows, or
synthesizing all or part of a coefficient via a product.
The scope of the lower bound matters if those operations
become cheap.

`relax` proves that the number of paid slots cannot increase
with the permitted radius. `best` selects the smallest radius
that fits an extra-word budget. The all-base plan at radius N
is always available. `tests` proves a bisection bound and
`nine` specializes it to 258. One size evaluation currently
visits D(D+1)/2 residue rows plus the outer array. The selector
constructs no CRC coefficients. Provision tables once a plan
has been chosen. Construction uses one logarithmic synthesis
per stored coefficient. The prototype uses a nested array
for every active distance and an array entry for every residue
even when its individual row is empty. Do not count a row
pointer as a single data bit.

## Evidence

[The frontiers](Data/PivotFrontiers.csv) retain the first
radius at each distinct optimal storage cost. The one-sided
and symmetric classes have separate frontiers. Each of the
two length domains has 42 one-sided and 46 symmetric points.
Here are complete-match examples for N = 258.

| Extra XOR cap | Earlier only, words | Either side, words | Either side, data bytes incl. M | Residue rows |
|---:|---:|---:|---:|---:|
| 0 | 33408 | 33408 | 134668 | 33411 |
| 1 | 10226 | 8234 | 33972 | 8385 |
| 2 | 4941 | 3833 | 16368 | 3741 |
| 4 | 1909 | 1459 | 6872 | 1326 |
| 8 | 620 | 466 | 2900 | 406 |
| 258 | 0 | 0 | 1036 | 0 |

Data bytes assign four bytes per CRC word. This figure
omits the indexing overhead described above. The small-case
oracle chooses an anchor at every possible position that
covers the leftmost outstanding request, then solves the
suffix beyond its reach. Because coverage is contiguous, the
remaining requests form a suffix. It has quadratic work in
the number of positions and linear retained scores.
All 47952 interval problems agreed. The 5103 cases with
stop ≤ 8 also agreed with enumeration of every nonzero-position
subset. The independent ranges include empty intervals and
unequal backward and forward step limits.

The full lookup replay uses a forward running XOR of the shared
M values as an independent coefficient oracle, checking
2923140 queries from 44 profiles. These cover each d = 1…258,
both length domains, both direction policies and 11 radii.
Extra controls use d = 32768 and lengths inside and outside
the table. Reproduce with

```bash
set -euo pipefail
lake build PivotStudy
lake exe PivotStudy --oracle | grep '47952 interval problems, 5103 subset comparisons'
lake exe PivotStudy --check | grep '2923140 matrix queries, 44 profiles'
lake exe PivotStudy --frontier | cmp - Research/Data/PivotFrontiers.csv
```

## Handoff

Restrict all lookup inputs before indexing. Use the integer
quotient and remainder of n by d, retain the base for q ≤ f,
and calculate the slot directly otherwise. In the descending
case the intervening XOR still includes the **higher** endpoint
and excludes the lower one. A reversed half-open convention
gives the wrong word. Never use an absent cell as a silent
zero coefficient. The proofs rule out that path at valid
addresses. To reduce index storage, consider
transposing the residue rows within each distance. We have measured
no native execution times. Minimizing memory at a peak cap
does not imply minimum average latency or minimum work on an
observed parse.
