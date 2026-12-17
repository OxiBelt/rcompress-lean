# One bonus enforces the middle-width constraint

[MiddleConstraint](../RCompress/Formats/Brotli/Snapshots/Order/MiddleConstraint.lean) adds a reward when the size-four prefix includes every label used on the final page. This happens at precisely one prefix for a qualifying order with more than four labels. With a smaller alphabet every order qualifies, so omit the bonus. The prior reward is at most four times the number of preceding groups. A prize one greater forces feasibility whenever possible and leaves the ordering among feasible permutations unchanged.

The test has k copies of a group containing labels 0 through 3 and a last group containing only label 4. Putting 4 outside the first four positions saves k prior width units. A prize of k can therefore tie the very case meant to be excluded. With no feasible order the constrained promise is vacuous, and the enclosing procedure still compares both extreme orders.

[MPBonusStudy](../Experiments/MPBonusStudy.lean) enumerates 144 families. [MPBonus](Data/MPBonus.csv) uses 4k + 1 as the sentinel minimum for an empty feasible set and reports equal reward witnesses for the smaller prize. Reproduce with `lake exe TailObjectivesStudy MPBonus | cmp - Research/Data/MPBonus.csv`.
