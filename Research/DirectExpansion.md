# Expanding only surviving successors

## One position

At an input position i enumerate each edge t supplied by the
[graph](DirectPaths.md). Skip a mandatory distance above the
cap. Read the successor row at i+size(t). For each witness in
that row, keep every legal coding offer and prepend its token
and tag, price increment and backward direct profile.

[LabelExpansion](../RCompress/Algorithms/Waves/LabelExpansion.lean) proves soundness directly from the graph factorization.
For coverage factor an arbitrary viable parse. Its successor
can be replaced by an equivalent-state row with a no-worse
committed charge and direct profile. The very same offer
remains legal. `Row.earlier` preserves the order across that
offer, recovering a dominating predecessor in the pool.
The proof does not require comparing unrelated entropy states.

`size` bounds the number of proposals by ERB for E outgoing
edge occurrences, at most R stored witnesses per later row
and at most B choices on a transition. Bound the cost of
finding edges and evaluating each coding offer separately.
When a successor state has no such offer, the edge contributes
nothing for that state.

## Isolated differential test

[PPoolStudy](../PPoolStudy.lean) prepares successor rows with the exhaustive projected
oracle and tests only the expansion step. Five sources, four
depths and three widths yield 2,315 generated proposals versus
15,588 viable labels, with strict reductions at 192 positions.
Each proposal was an actual enumerated witness and all original
labels were covered. Reproduce [PPool](Data/PPool.csv) with `lake exe PPoolStudy | cmp - Research/Data/PPool.csv`. The aggregate
bound of 3,298 counts candidate slots. The experiment intentionally
uses exhaustive suffixes, so the number of proposals alone is
not an end-to-end execution cost.
