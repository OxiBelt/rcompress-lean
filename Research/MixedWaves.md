# Handoff · Optimal mixed copy waves

## Executive result

A copy can use both direct and indexed waves. In an additive, constant
price model the exact weighted optimum can be found in a number of
candidate evaluations bounded by the lane capacities, independent of
copy length. A late partial wave creates a real saving in the model,
but that saving is bounded. The target use is a small table or a
closed-form dispatch choice, subject to future implementation costs.

The Lean namespace is `RCompress.LZ.Exchange`. The model uses consecutive
active lanes. Treat the results as a scheduling study. In particular,
do not assume real gather, shuffle or division costs are constant.

## Derivation

Let a = min(distance, width), b = width. The direct and indexed modes
have positive capacities a and b and nonnegative integer prices u and v
per issued wave. The target length is n.

1. A schedule with x direct and y indexed waves satisfies ax + by ≥ n.
   `Tiling.covers` proves necessity. `render_valid` and `render_counts`
   prove that any such cover can be realized using at most x and y waves
   by filling direct waves first, clipping the last, and then emitting
   the remainder with indexed waves.
2. With y fixed, the minimum direct count is ⌈max(0,n−by)/a⌉. Iterating
   y from zero through ⌈n/b⌉ gives `allCounts`. `allCounts_cover` shows
   that every cover is weakly dominated by a member of this list on
   the two count coordinates. This larger list is appropriate for
   arbitrary monotone objectives.
3. For the linear objective ux + vy, put g = gcd(a,b). Exchanging a/g
   indexed waves for b/g direct waves preserves capacity. If the direct
   group costs no more, convert every full group of indexed waves and
   keep y modulo a/g. Enumerate only these remainders and top up with
   direct waves. Otherwise exchange the mode roles.
4. `optimal` proves global minimality over capacity covers.
   `synthesis_optimal` transfers it to every legal ordered tiling.
   `execute_spec` proves correctness of any tiling under the copy caps.
   `synthesized_eq_scalar` proves the synthesized result matches scalar
   replay. The history base advances after every issue.

`choices_size` is a/g in the first branch or b/g in the second. In a
unit-cost arithmetic model this is one gcd, that many top-up evaluations
and a linear minimum search. The executable materializes a list of choices.
A running minimum reduces auxiliary choice storage to one pair and its
price. These counts exclude producing n bytes and constructing or
dispatching the plan. Large integer arithmetic is not unit cost in Lean.

## Sensitivity and counterexamples

- `strict_family` proves that for a = 2, b = 4, prices 2 and 3 and length
  4t+1 with positive t, the optimal work is 3t+2. Either uniform mode
  costs strictly more. At t = 1 a single direct and a single indexed
  wave cost five instead of six.
- `tuned_optimal` proves optimality with a fixed one-time surcharge for
  using both modes. Compare both pure choices and the unpenalized
  optimizer under the new bill. Every genuinely mixed competitor pays
  the surcharge. Rendering groups the modes, so at most one switch is
  needed. A penalty that depends on the direction or the data needs a
  fresh model.
- `setup_threshold` proves that when this surcharge is at least max(u,v),
  some pure schedule does at least as well. Rounding up the mode with
  smaller cost per unit capacity adds at most one of its waves above a
  fractional lower bound.
- `LZ.stale_pruning_loss` rejects the idea of retaining the old direct
  wave equivalence after changing the scheduler. At length 11, width 6
  and prices 2 and 3, distances four and five both need three direct
  issues. The optimal mixed costs are six and five. The direct pruning
  rule loses the point (12 bits, 5 work, 5 history).
  `LZ.mixed_exact` restores the frontier for ordered token prices and the
  unpenalized scheduler by taking strict records of the new objective.
  Its retained bound is width. The 32 cap has not been established for
  this replacement bill.

## Reproducible experiment

Run `lake exe Discovery`. `mem_allTilings` certifies an independent search
over all wave orders and all active lane counts. For widths 1 through 8,
every direct capacity from 1 to width, and lengths 0 through 8, the
experiment enumerated 185,513 ordered tilings. Eight price pairs including
zero prices give 2,592 optimization problems. Each was checked for exact
cost, scalar agreement and setup charges 1, 2 and 8.

The sensitivity sweep considers all 256 lengths from 3 through 258 and
each effective direct capacity once. A win is a strict saving against
the cheaper uniform mode. This distribution deliberately gives each
capacity equal weight. It is not a corpus frequency model.

| Width | Direct / indexed price | Pairs | Wins | Wins after one extra unit | Maximum saving |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 / 3 | 1024 | 276 | 0 | 1 |
| 8 | 2 / 3 | 2048 | 585 | 54 | 2 |
| 16 | 2 / 3 | 4096 | 1112 | 70 | 2 |
| 32 | 2 / 3 | 8192 | 2010 | 87 | 2 |
| 64 | 2 / 3 | 16384 | 3298 | 76 | 2 |
| 64 | 1 / 1 | 16384 | 0 | 0 | 0 |
| 64 | 1 / 2 | 16384 | 1243 | 0 | 1 |
| 64 | 3 / 7 | 16384 | 2374 | 1207 | 5 |

The high sensitivity makes the fixed-cost assumption a priority for
future hardware validation. Retain a scalar fallback. Compare a table
lookup with arithmetic selection, accounting for cache pressure, tail
masking, wraparound and mode setup before adopting a mixed plan.
