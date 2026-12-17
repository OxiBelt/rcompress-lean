# All three searches attain the family minimum

[ShortOrders](../RCompress/Formats/Brotli/Snapshots/Order/ShortOrders.lean) separates four requirements on the solver. Each answer must be a permutation. The first and second optimize the two specified lexicographic orders. The third supplies the conditional minimum whenever its feasibility condition is witnessed. The three-point theorem applies to any implementation discharging those requirements.

The prepared implementation therefore needs at most three ordinary subset searches as a starting point. Their workspace can be recycled, retaining only the relevant orders and one prepared bank. The result is an exact minimum for these page coordinates, without any assertion of optimality over other memory representations.

[MPFillStudy](../Experiments/MPFillStudy.lean) evaluates every permutation for alphabets through seven labels. [MPFill](Data/MPFill.csv) records all three prices and the independent minimum. Small alphabets cannot force the third call because their terminal width is bounded by three. Reproduce with `lake exe TailObjectivesStudy MPFill | cmp - Research/Data/MPFill.csv`.
