# A set reward on every nonempty prefix

[AdditiveObjective](../RCompress/Formats/Brotli/Snapshots/Order/AdditiveObjective.lean) gives every label set a nonnegative reward. A proposed order receives the sum of rewards of its successive prefix sets. The score can depend on which labels have appeared at each length. It cannot distinguish two permutations of the same prefix except through rewards already earned at earlier prefixes.

Appending a final element leaves every earlier prefix unchanged. The remaining summand is the reward of the whole set. This yields a reverse representation with constant-time list extension and a certificate consisting of an order and a total. A later application must prove that its physical objective fits the set-reward model.

[MMScoreStudy](../Experiments/MMScoreStudy.lean) checks direct and reverse accumulation and retains changes caused by reversing only the proposed order in [MMScore](Data/MMScore.csv). A final-set score alone would systematically miss these differences. Reproduce with `lake exe OrderGridStudy MMScore | cmp - Research/Data/MMScore.csv`.
