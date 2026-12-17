# Translate decisions to full admission conditions

[SurveyThreshold](../RCompress/Algorithms/Checkpoint/Variable/SurveyThreshold.lean) converts the no-fault case to existence of a legal reference expansion with its exact emitted size. The span theorem then gives policy support, seed and total credit. The other direction reconstructs a success from these conditions. The error theorem separately preserves which error the reference feed reports.

[NGAdmitStudy](../Experiments/NGAdmitStudy.lean) varies the length bounds through degenerate policies, including minimum above maximum. [NGAdmit](Data/NGAdmit.csv) uses a literal followed by two copies and exercises short grants, invalid lengths and missing sources. Any future implementation can compute the decision before it knows the actual source length. Reproduce with `lake exe VariableFaultStudy NGAdmit | cmp - Research/Data/NGAdmit.csv`.
