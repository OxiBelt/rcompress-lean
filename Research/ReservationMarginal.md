# One more slot of terminal demand

[PriceJump](../RCompress/Algorithms/Reservation/PriceJump.lean) writes F(x) for the sum of the [optimal inverse chain](ReservationDepthLevels.md) and D(x) = F(x+1)−F(x). The recurrence F(x) = x+F(P(x)) also holds at zero. The [unit step property](ReservationStepSize.md) and strong induction establish strict increase using only the geometry. The earlier [increment estimate](ReservationIncrement.md) bounds D(x) from above. The price becomes the offline minimum for budgets satisfying the local reach hypotheses.

[NUJumpStudy](../Experiments/NUJumpStudy.lean) checks that the successive differences telescope on four growth laws in [NUJump](Data/NUJump.csv). This independently verifies that a saturating natural subtraction has not hidden a decrease. Reproduce with `lake exe GrowthJumpsStudy NUJump | cmp - Research/Data/NUJump.csv`.
