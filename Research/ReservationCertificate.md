# A minimax certificate without executable search

[MinimaxCharacterization](../RCompress/Algorithms/Reservation/MinimaxCharacterization.lean) defines a certificate for history xs and number g. The path must be valid and meet g at every actual stop. Every valid competitor with any declared upper allowance k must have g ≤ k, and at k ≤ g its terminal bill must be at least that of xs. The statement refers to the original budget and comparisons, independent of the optimized search or its execution order.

[NSClassStudy](../Experiments/NSClassStudy.lean) tests all pairs of accepted candidate histories in [NSClass](Data/NSClass.csv). The difference between ties on primary loss and uniqueness on both objectives matters when selecting an implementation witness. Reproduce with `lake exe GrowthMinimaxStudy NSClass | cmp - Research/Data/NSClass.csv`.
