# When exactly one rejection bit is needed

[ExactWidth](../RCompress/Algorithms/Checkpoint/Variable/ExactWidth.lean) separates the exact-power-of-two case from the range with spare capacity. A sparse success code saturates its minimum width. One new response forces a larger width. In the dense regime the geometric sum leaves room for at least one more response. Pure invalid or pure exhaustion needs no data once the parameters are known.

[NGFormulaStudy](../Experiments/NGFormulaStudy.lean) checks the count and width for empty, literal, local, distant, mixed and invalid traces in [NGFormula](Data/NGFormula.csv). These are bit-level capacities. A byte-addressed store that reserves whole bytes for small flags has a separate alignment and packing cost. Reproduce with `lake exe VariableFaultStudy NGFormula | cmp - Research/Data/NGFormula.csv`.
