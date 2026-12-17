# Handoff · FSE intervals and reverse indexes

This study covers [RFC 8878 §§3.1.1.3.2 and 4.1](https://www.rfc-editor.org/rfc/rfc8878.html).
The namespace is `RCompress.Zstd.FSE` except for the logical reverse reader
in `RCompress.Zstd.Reverse`. The entropy state is distinct from the
[repeat history](RepeatStates.md).

## Verified input and construction

The reverse reader accepts exactly a useful bit sequence followed in
physical order by a one-bit marker and zero padding. The logical list
is in *consumption* order. An integer extracted backwards uses
`readHigh` on this list. `Reverse.read_iff` proves both directions.
A zero final byte is invalid.

For normalized frequencies the direction changes. Read the four low
bits forward for the accuracy log minus five. With m the remaining
mass plus one, `BoundedField` uses h = 2^⌊log₂ m⌋ and threshold 2h−m−1.
A low field less than the threshold needs no further bit. Otherwise
the next bit selects between the lower and upper value ranges.
`getBound_exact` proves the short case preserves that next bit.
A field of zero means mass −1 with absolute contribution one. A field
of one introduces a zero run with two-bit continuation flags.

`Counts.mass` proves exact exhaustion. `description_iff` proves
successful parsing equivalent to the frequency and padding relation
with the exact following bytes. `Description.Valid.emits` proves the
writer covers the legal distributions, combining consecutive zeros.
The representation omits unused trailing symbols. The caller supplies
the format's maximum log and alphabet size. Use at most 9/36 for
literal lengths, 9/53 for match lengths, 8 for the offset log and
6 for a compressed Huffman weight table. A one-symbol RLE mode is
separate from normalized FSE descriptions.

`walk_perm` proves the odd RFC stride permutes a power-of-two table.
`spread_perm` proves filtering out the high reserved slots is equivalent
to placing each ordinary state once. `placement_perm` adds the reverse
allocation of −1 slots. `symbols_count` proves scatter preserves each
mass. `decorate_eq` refines the independent prefix-count definition
using one counter per symbol. The construction uses one pass over the
table for spreading and another for ranking, plus alphabet expansion.

## An inverse without a linear search

Let T = 2^L and let a symbol occupy p states with 0 < p < T. Sort its
states by increasing index. Use k = ⌊log₂ p⌋+1 and D = 2^(L−k).
The first 2^k−p states each cover 2D successors. The remaining
2p−2^k states cover D each. The narrow intervals start at zero, and
the wide intervals start at C = (2p−2^k)D.

For successor y < T the predecessor's rank in this symbol's sorted
state list is

- (2^k−p) + ⌊y/D⌋ for y < C,
- ⌊(y−C)/(2D)⌋ otherwise.

The output extra field equals y minus the interval base. For a
power-of-two mass all intervals are wide under this parameterization.
The case p = T needs the separate one-symbol representation.

`Split.normalized_inverse` proves existence and uniqueness of this
rank. `description_layout` certifies the required layout for every
active symbol of an admitted description. `Table.index_exists` and
`Table.index_unique` connect the arithmetic to the independent
`Table.Edge` relation. `Table.index_eq_linear` proves equivalence
with a complete table scan. `Table.step_exact` checks the decoder
transition including its bit suffix.

## Costs and experiments

Use `Table.compileOne` once per needed symbol. It scans T states
and stores one index for each matching state plus the partition.
Precomputing all A symbols this way costs AT inspected slots and
stores T state positions in total, plus A partitions. Each valid
indexed lookup then uses one comparison, fixed arithmetic on the
parameters, one position lookup and bit emission. The divisions are
by powers of two. The baseline tests up to T intervals before
re-reading a successful cell for emission. Rebuilding the index per
lookup is a poor choice for rare symbols.

Run `lake exe Discovery`. The sweep queries every successor for
each active symbol once. Costs are logical inspections, independent
of host timing.

| Table | States | Symbols | Queries | Linear predicate tests | Index setup visits | Stored positions |
|---|---:|---:|---:|---:|---:|---:|
| LL | 64 | 36 | 2304 | 78912 | 2304 | 64 |
| ML | 64 | 53 | 3392 | 113888 | 3392 | 64 |
| OF | 32 | 29 | 928 | 15568 | 928 | 32 |

Include a further position read per query and the partition access
when evaluating the indexed path. A single reverse pass building
all symbol buckets would lower setup work. Its implementation and
a proof that it preserves the rank order are future refinements.

The three generated arrays also match every numerical state in
[RFC 8878 Appendix A](https://www.rfc-editor.org/rfc/rfc8878.html#section-appendix.a),
after removing the duplicate first row in each table under
[verified erratum 6441](https://www.rfc-editor.org/rfc/inline-errata/rfc8878.html).
These are kernel checks against independent fixtures. `lake test`
also covers every bounded integer for maxima 1 through 513,
truncated and sparse descriptions, state transitions, single-symbol
rejection and 72 reverse payload lengths.

These results establish table and transition properties. They leave
the interleaving order, initial states and final consumption of a
complete Zstandard sequences section to the next layer.
