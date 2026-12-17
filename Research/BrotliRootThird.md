# The winning conditional order without repricing

[ThirdDecision](../RCompress/Formats/Brotli/Snapshots/Order/ThirdDecision.lean) binds the third root to the proved adjusted-credit comparison. On a win, combine the already predicted point with that root's actual reversed path. On a miss, keep the record for the better extreme. This works even if the middle answer admits several last widths at the same prior price.

The projected point is assigned only to a proved win. Assigning it to every attempted middle answer would understate some losing layouts and make the presence of an interior solution a circular assumption.

[MTHiddenStudy](../Experiments/MTHiddenStudy.lean) varies unit size, terminal length and preparation cap on two matched group families. [MTHidden](Data/MTHidden.csv) checks the complete quoted record against direct evaluation. Reproduce with `lake exe RootChoiceStudy MTHidden | cmp - Research/Data/MTHidden.csv`.
