# Select exactly the nondominated reader policies

[ReaderPolicies](../RCompress/Algorithms/Reservation/ReaderPolicies.lean) compares terminal-write minimization, stopping-loss minimization and powers of two. Each yields a five-component cost. Remove a policy only if another costs no more in every component and strictly less in some component. A policy with the same vector as another remains a valid option.

The theorem quantifies over the three declared strategies at fixed packetization and credit. It does not establish a global optimum over all possible growth rules. [OBPlanStudy](../Experiments/OBPlanStudy.lean) uses separate numeric lists and a strict sum inequality after componentwise comparison as a cross-check in [OBPlan](Data/OBPlan.csv). The sum is used only to distinguish a strict improvement after dominance is established. Reproduce with `lake exe GrowthQuoteStudy OBPlan | cmp - Research/Data/OBPlan.csv`.
