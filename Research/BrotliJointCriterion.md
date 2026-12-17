# A direct membership test for an arbitrary pair of summaries

[JointClassification](../RCompress/Formats/Brotli/Segmentation/JointClassification.lean) interprets a rotation of period d at length n as the effect of n mod d maximal requests. It reduces the question modulo twelve and applies the exact structured masks. The proof is an equivalence with existence of one real byte string producing both summaries for any supplied Shift parameter.

Use the criterion only after checking the numeric domains. Below length 25 use the verified finite layers. Ignoring the prescribed phase admits incorrect permutation pairs.

[MCClassStudy](../Experiments/MCClassStudy.lean) records the checks in [MCClass](Data/MCClass.csv). Reproduce with `lake exe BrotliPhasesStudy MCClass | cmp - Research/Data/MCClass.csv`.
