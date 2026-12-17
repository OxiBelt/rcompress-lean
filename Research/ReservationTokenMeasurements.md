# Simulate all nonterminal DEFLATE transfers

[TokenMeasurements](../RCompress/Algorithms/Reservation/TokenMeasurements.lean) reconstructs each nonterminal row from the expanded lengths and proceeds at the enlarged prefix. A failure at any step yields no successful log. The final group contributes output directly and no history update. Dividing by a group size and charging all resulting packets would overstate work whenever the final payload is nonempty.

[ODMeasureStudy](../Experiments/ODMeasureStudy.lean) compares measured and projected rows, including trailing invalid matches and empty input in [ODMeasure](Data/ODMeasure.csv). Variation across windows illustrates why one global threshold is inappropriate for advertised zlib windows. Reproduce with `lake exe CompactSurveyStudy ODMeasure | cmp - Research/Data/ODMeasure.csv`.
