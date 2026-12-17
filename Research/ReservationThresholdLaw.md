# Exact reduction and uniqueness

[RegretReduction](../RCompress/Algorithms/Reservation/RegretReduction.lean) replaces c(n) by the price of a true minimum for target n. Being under that price plus g implies being under every valid competitor's price plus g. Conversely, the universal comparison applies to that minimum. Therefore the [additional cap](ReservationAdditional.md) enforces the desired [worst excess](ReservationWorst.md) exactly.

Any two winners for the same budget and target must have identical worst excess. Both are then minimum-cost histories for the same transformed cap. The [uniqueness of terminal optima](ReservationEarliest.md) forces equality of their entire paths. This justifies option equality without relying on tie order inside an evaluator.

[NSEquationStudy](../Experiments/NSEquationStudy.lean) checks all candidates on the chosen small controls in [NSEquation](Data/NSEquation.csv). The first accepted threshold is a property of the workload and the original three caps. Reproduce with `lake exe GrowthRegretStudy NSEquation | cmp - Research/Data/NSEquation.csv`.
