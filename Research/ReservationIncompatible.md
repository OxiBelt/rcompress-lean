# The first conflict between terminal optima

[HorizonConflict](../RCompress/Algorithms/Reservation/HorizonConflict.lean) proves that clipping twice at decreasing ceilings equals clipping directly. At two the unique optimum is [2]. At three it is [3,1], which clips to [2,1]. Thus even a longer history that could be shortened after the fact cannot satisfy both optima. The direct history [2] handles zero, one and two.

[NNConflictStudy](../Experiments/NNConflictStudy.lean) records the minimum possible maximum and sum of excess writes after clipping in [NNConflict](Data/NNConflict.csv). At eleven the terminal optimum has worst excess five while another schedule achieves four. These finite minima are executable enumeration results. Even this favorable clipping model has an unavoidable tradeoff. Charge the actual reservation at each stop for an online comparison. Reproduce with `lake exe GrowthRecoveryStudy NNConflict | cmp - Research/Data/NNConflict.csv`.
