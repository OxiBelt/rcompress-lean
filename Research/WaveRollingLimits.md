# Bounded relative predecessor updates

## Relative coordinates

For a program position t counted from one, level j and maximum
issue width W, let a = 2^j and p be the a-th ancestor of t. Store
D = W when p = 0, and otherwise min(W,t−p). The root sentinel
represents every terminal source, including a literal. The
[interval predicate](WaveLimits.md) needs only the maximum of
the actual ancestor and t−W, which is exactly t−D.

[RollingLimits](../RCompress/Algorithms/Waves/RollingLimits.lean) proves the two-half composition law. If D is not saturated,
the predecessor is t−D. The next value is the lesser of W and
D plus the corresponding distance at that predecessor. The
first level can be derived from the operation and the number
of previous positions capped at W−1. No running total is needed
to generate the distance. A positive history reference beyond
the issue-local program still requires the original preflight.

## Retention bound

A legal operation strictly decreases a nonterminal index. At
level j the distance is at least min(W,a). The second lookup
therefore matters only when

    a ≤ D   and   D+a < W.

The maximum useful age is W−a−1, provided 2a < W. Otherwise
the entire level needs no history for making the next jump.
`update` proves equality for an arbitrary past lookup correct
only on the specified ages. A live ring should be queried before
the newest entry overwrites its oldest usable slot.

The bound concerns historical entries of this kind of jump
table. Input decoding, the previous endpoint maximum and
predecessor price storage are separate. The direct reference
in [WLagStudy](../WLagStudy.lean) recomputes global ancestors to check all clipped
updates. At W = 64 the first five history depths have lengths
62, 61, 59, 55 and 47. Levels five and six need none. The
observed lookup proportion is workload-dependent. Reproduce
[WLag](Data/WLag.csv) with `lake exe WLagStudy | cmp - Research/Data/WLag.csv`.
