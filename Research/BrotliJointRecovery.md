# Recover the joint code from observable boundary results

[PairedClosure](../RCompress/Formats/Brotli/Segmentation/PairedClosure.lean) reconstructs the full code by asking for the four outcomes of a fixed Shift parameter and the three Ferment outcomes. Shift segmentation is independent of the parameter. These seven observations suffice for the reverse implication.

[MCEndStudy](../Experiments/MCEndStudy.lean) verifies reconstruction from the two projections for each live state in [MCEnd](Data/MCEnd.csv). The rank pattern is a clue that both marginal maps cannot vary independently. Reproduce with `lake exe BrotliPhasesStudy MCEnd | cmp - Research/Data/MCEnd.csv`.
