# Use rational limits without approximate rounding

[PriceConstraints](../RCompress/Algorithms/Reservation/PriceConstraints.lean) uses a common positive denominator d with independent numerators h, p and r. For a stopping length n, a held count y must satisfy y d ≤ h n. The same convention applies to the coexistence peak and cumulative writes. All arithmetic uses natural numbers. In a bounded representation, check products before division or use a proved wider accumulator.

[NLScaleStudy](../Experiments/NLScaleStudy.lean) compares the executable component caps with exact scaled inequalities, including zero demand, in [NLScale](Data/NLScale.csv). The later planner relies on monotonicity of the available byte limits and does not require these particular formulas. Reproduce with `lake exe ReservationLimitsStudy NLScale | cmp - Research/Data/NLScale.csv`.
