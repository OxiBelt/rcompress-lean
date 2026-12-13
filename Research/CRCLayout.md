# A flat index for reversible CRC checkpoints

The [residue matrix](CRCCheckpoints.md) minimizes the number
of extra coefficient words at a chosen worst-case XOR cap.
Its direct representation creates an array per residue class.
At radius 4 and length limit 258 this is 1326 rows for 1459
paid words. This study removes that index by transposing each
distance's rows. It supports the all-cuts domain, lengths
0 through N, including the shorter prefixes needed inside a
DEFLATE token. The word-count optimum for this domain remains
unchanged by the transposition.

## A column needs no offsets between residues

Let b and f be the maximum backward and forward steps.
Define A = f + 1, W = b + 1 + f, and D = floor(N/A).
For a fixed positive d, the query length is r+dq with
0 ≤ r < d. Every residue now starts its first paid interval
at q = A. Column j corresponds to the slot beginning at
A+Wj. A coefficient for residue r belongs in that column
exactly when

    r + d(A + Wj) ≤ N.

Thus only the last column can be short. The existing slots
within that column form a prefix of [0,d). Store the matrix by
columns at index dj + r within its distance. For a given d set

    X = max(0,N + 1 − dA)
    Z = dW
    seats(d) = d floor(X/Z) + min(d, X mod Z).

`present` connects membership to the quotient interval.
`compact` proves that replacing the pitch Z by d preserves all
indices within the first d positions of every column.
`rank` proves the exact index equivalence, including the
clipped final column. `howMany` counts entries for one residue
and `reshape` sums them to the formula above. `total` proves
equality to the minimum word count from the matrix. It also
gives a cheaper sizing algorithm. A full size query now takes
D distance terms plus a zero sentinel, with bounded integer
arithmetic for the DEFLATE profile. The matrix evaluates
D(D+1)/2 residue counts.

## A directory in 16-bit words

Distance zero has no entries. Prefix sums of the sizes for
distances below d give an offset into a single flat array.
Store the offset for d at index d−1. Distances above D never
need a checkpoint. The threshold test precedes any directory
access. `room` bounds each distance by N+1−d words for
1 ≤ d ≤ N. `triangle` bounds the cumulative directory by
N(N+1)/2. For N ≤ 258 even the full data count fits in 16 bits.
`concrete` proves that storing the offsets as actual
`UInt16` values preserves each address. The offset counts
**words**. Multiplying by four to form a byte offset can
require a wider integer.

`block` proves the address in the flattened storage.
`flatPaid` shows that this realizes the abstract checkpoint
assignment. `flat_eq` and `preservesFlat` prove the exact
coefficient and prefix-state semantics, including the
logarithmic fallback above N. The construction requires
first = 0. Use the general matrix for a restricted domain
such as whole matches only, or explicitly include the extra
short cuts. The 16-bit directory equivalence requires N ≤ 258.

## Charge both data and addresses

A packed plan with E extra coefficients uses

    4(N+1) + 2D + 4E bytes.

This counts logical contents using four bytes per CRC word
and two bytes per offset. It excludes object headers, boxed
values, alignment, construction temporaries, the plan fields
and the executing code. `footprint` matches the actual
element counts of the Lean arrays. `smallBytes` gives a
uniform bound of 135196 bytes. The no-XOR entry of the table
attains it for N = 258.

`sameChoice` proves a faster search with the same word
budget as before. `select` adds the directory charge.
`declines` proves monotonicity, `none_iff` characterizes
insufficient space, and `fits` proves minimality of the
selected radius in the same direction class. The optimality
comparison charges every competing assignment the prescribed
two-byte index per active distance. Different address
representations are outside the comparison. At N = 258 each
search uses at most nine price evaluations. This cost is
paid at plan selection, with no binary search at lookup time.

## Test results and handoff

The [frontiers](Data/RankFrontiers.csv) separate the two
direction policies and retain only changes in storage.

| Extra XOR cap, either direction | Shared bytes | Extra data bytes | Index bytes | Total bytes | Residue counts → distance terms |
|---:|---:|---:|---:|---:|---:|
| 0 | 1036 | 133644 | 516 | 135196 | 33411 → 258 |
| 1 | 1036 | 32936 | 258 | 34230 | 8385 → 129 |
| 4 | 1036 | 5836 | 102 | 6974 | 1326 → 51 |
| 8 | 1036 | 1864 | 56 | 2956 | 406 → 28 |
| 258 | 1036 | 0 | 0 | 1036 | 0 → 0 |

A concrete boundary case is a budget of 6872 bytes. A
coefficient-only model would admit four extra XORs. The
directory pushes that plan to 6974. Under this budget the
symmetric selector returns five and uses 5250 bytes.
The measurements concern exact storage, without a prediction
of cache hits or machine throughput.

`RankStudy` compared every cell of the transposed layout
with the earlier matrix over 176 setups, including zero
capacity, one-element domains and full DEFLATE coverage.
All 231426 paid cells and 3285810 coefficient queries
agreed. A linear scan checked 771 search thresholds,
testing budgets at, above and below each distinct price
in the sampled domains.

```bash
set -euo pipefail
lake build RankStudy
lake exe RankStudy --selection | grep '771 threshold checks'
lake exe RankStudy --compare | grep '176 layouts, 231426 paid cells, 3285810 table comparisons'
lake exe RankStudy --frontier | cmp - Research/Data/RankFrontiers.csv
```

Preserve the distance-major, column-major, residue-minor
order. An empty distance-zero entry has size zero and no
directory cell. Start with the base test q ≤ f, where
the only initial lookup is M(r). For a paid lookup, obtain
the slot j by division of q−A by W. Add dj+r to the
directory word. Recompute the clipped anchor's position
before applying the XOR patch. Keep the table bound to its
exact direction policy, radius and length limit. The
reference builder synthesizes each stored word individually
and temporarily constructs lists. Provision once when reused.
For short-lived contexts, include setup costs and compare
the immediate checksum fallback before allocating a table.
