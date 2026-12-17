# Joint uniform budgets for reservation, overlap and traffic

[JointRatios](../RCompress/Algorithms/Reservation/JointRatios.lean) uses the same [unknown stopping length model](ReservationSteps.md). Use H = h/d for the held-capacity ratio, P = p/d for transient coexistence and R = r/d for writes. The effective growth factor is A = a/d. The target uniform condition is A > 1 and R(A−1) ≥ A². This chapter proves the algebra of the proposed condition. Later sections derive both directions independently and identify its exact rational Pareto frontier.

The reasoning concerns an initially empty history, fully initialized replacement arrays, one-byte arrivals and a deterministic plan chosen for a known final ceiling with unknown actual demand. A policy window remains an upper limit. No claim of priority in online bidding theory is intended. The working question is which guarantees a specific decoder layout can admit at once.

[NMPriceStudy](../Experiments/NMPriceStudy.lean) directly tests the inequality on integer grids in [NMPrice](Data/NMPrice.csv). The transient term p−d subtracts the previous resident array. Without this term a seemingly legal live allocation can exceed the combined memory allowance. Reproduce with `lake exe ReservationJointStudy NMPrice | cmp - Research/Data/NMPrice.csv`.
