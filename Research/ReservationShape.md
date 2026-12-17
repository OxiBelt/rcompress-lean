# A local criterion for the maximum-step rule

[GrowthLaw](../RCompress/Algorithms/Reservation/GrowthLaw.lean) works with a strictly increasing function H satisfying H(x) > x and an inverse threshold P with P(y) ≤ x exactly when y ≤ H(x). A budget applies if every affordable edge ends at most at H(x), and a cheapest prefix ending at x can afford H(x). These local hypotheses contain no statement about the early-stop optimum. Later proofs construct actual instances.

[NTLawStudy](../Experiments/NTLawStudy.lean) checks a family H(x) = x+m, P(y) = max(0,y−m) for eleven increments m in [NTLaw](Data/NTLaw.csv). The experiment tests the inverse inequality separately from feasibility of any particular paid history. Reproduce with `lake exe GrowthLevelsStudy NTLaw | cmp - Research/Data/NTLaw.csv`.
