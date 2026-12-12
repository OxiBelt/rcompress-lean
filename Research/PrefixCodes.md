# Handoff · Canonical codes and exact table planning

## Construction and correctness

The namespace is `RCompress.PrefixCode`. A width of zero means an
absent symbol. Zero-bit singleton codes need a separate counted
reader. Positive widths are bounded by a declared depth. At depth w
compute the number of occupied slots by doubling the preceding count
and adding the number of symbols of length w. `Fits` checks the final
capacity. `Fits.level` propagates this bound to every shorter length.

The start of a group is the occupied count less this group's count for
shorter-first codes. For longer-first codes it is the total capacity
less the occupied count. Add the count of prior equal-width symbols.
`gap` bounds the gap between unequal levels after rescaling to a
common depth. `prefix_range` turns a bit-prefix relation into a
numeric interval, and `prefix_free` rules out distinct codewords in
that interval. This works for undersubscribed books. Each wire format
must enforce its own completeness and singleton rules.

`Tree.compile_exact` proves that insertion into the trie preserves
the entire prefix-free entry relation. `fast_shape` verifies a second
construction using an array of running counters, avoiding the per-symbol
prefix count. The initializer still recomputes some group totals.
`fixed_agree` and `fixed_shape` connect all 288 shorter-first codewords
to [RFC 1951](https://www.rfc-editor.org/rfc/rfc1951.html). The longer-first
order serves [RFC 8878 §4.2](https://www.rfc-editor.org/rfc/rfc8878.html).
Code numbers are logical high-bit-first sequences at the tree boundary.

## Table layout model

The reader can use scalar traversal, a k-bit table followed by scalar
traversal of a residual subtree, or a scalar test followed by independent
child layouts. At most one lookup occurs on any path. A table entry
contains the number of bits actually consumed and the residual subtree.
Short input invokes the original reader. No bits beyond the supplied
suffix are needed. `descend_read`, `dispatch_eq` and `compile_equiv`
prove equality even on truncated, unused and invalid paths.

For a fixed histogram, assume sufficient lookahead at every planned
jump. A scalar test costs one unit, a probe P units and one initialized
entry S units. A k-bit jump reserves 2ᵏ slots. Work at a jump is hits
times P plus S times 2ᵏ plus scalar tests below k. A fork charges all
visits to its root plus the two child costs. The objective excludes
selector construction, codebook compilation and actual cache effects.
For a short final buffer the result is still correct, but charge fallback
separately in a streaming model.

`solve` tabulates subtree optima for every budget through B. At each
internal node it compares scalar, every affordable jump and all B+1
splits of the local budget across children. `solve_optimal` proves
minimality over all plans under the hard slot budget. `synthesized`
pairs this result with reader equivalence. Child choices carry cached
work. Candidate split evaluations are quadratic in B per internal node.
The reference recomputes histogram and residual statistics. Precompute
them and include planning and initialization in an end-to-end comparison.
The budget counts table entries, excluding the trie and planner rows.

## A negative result and its boundary

`Model.collapse` proves that when P ≤ 1, every layout can be replaced
by a root jump using the largest useful descendant lookahead, or by
scalar traversal if that width is zero. It uses no more slots and costs
no more under any nonnegative setup charge. The proof charges at most
one saved test per extra bit and uses that the root's table fits inside
the combined child budget. In this regime an expensive all-splits
search is unnecessary.

`strict_specialization` proves that this conclusion need not survive
P = 2. Use one one-bit symbol with 100 hits and eight four-bit symbols
with one hit each. The scalar baseline costs 132. Any root probe costs
at least 216. Test the root once and jump three bits only for the cold
half. This costs 124 with eight slots and zero setup charge. Benefit
depends on a skewed workload and the cost of dispatch.

## Executable evidence

Run `lake exe Layouts`. The normalized exhaustive oracle
(`feasible_iff`) matched the tabulated optimum in 510 problems over
21,342 feasible plans. The strict witness also passed 1,023 input
checks through nine bits. The following fixed-DEFLATE results use the
same codebook throughout. Each compiled plan is checked on every
symbol with three different suffixes. The uniform synthetic histogram
also includes the two reserved codebook leaves; it is a tree workload.

| Profile | Budget | Scalar | Best root or scalar | Adaptive | Slots used |
|---|---:|---:|---:|---:|---:|
| Uniform, P=1, S=0 | 128 | 2392 | 664 | 664 | 128 |
| Uniform, P=1, S=2 | 128 | 2392 | 920 | 920 | 128 |
| Lowercase literals hot, P=1, S=1 | 64 | 15496 | 5930 | 5930 | 64 |
| Length codes hot, P=1, S=1 | 64 | 16000 | 5174 | 5174 | 64 |
| Small block, P=2, S=3 | 128 | 263 | 245 | 245 | 16 |

The final row also warns against spending a budget just because it is
available. The cheaper plan leaves 112 slots unused. None of these
values are CPU throughput estimates.
