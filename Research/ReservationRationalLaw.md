# Paying the maximum memory step

[InverseLevels](../RCompress/Algorithms/Reservation/InverseLevels.lean) takes a = min(h,p−d) > d with a² ≤ r(a−d). At the largest feasible memory target H(x), the least parent is exactly x. The [certified inverse path](ReservationDirect.md) through H(x) must therefore reach it from the unique optimum at x. This proves the local affordability hypothesis for every such prefix, while the memory inequalities give the converse bound.

[NTApplyStudy](../Experiments/NTApplyStudy.lean) checks seven separately priced policies in [NTApply](Data/NTApply.csv), including the case where peak memory supplies the binding constraint and the direct shape can differ from conventional doubling. These observations are cross-checks of a proof quantified over all positive denominators. Reproduce with `lake exe GrowthDirectStudy NTApply | cmp - Research/Data/NTApply.csv`.
