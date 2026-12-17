# Read the output from previously computed fragments

[UniqueReadback](../RCompress/Formats/Brotli/Segmentation/UniqueReadback.lean) retains one array entry per original position. It first computes every active unit and then routes each output byte to the slot belonging to its leader. The within-unit offset is shared with the private-gather proof. Reading an empty follower is ruled out.

The scheme trades an additional result stage and storage for fewer transform evaluations. Keep the input and staged outputs immutable until the dependent reads have completed.

[MEGatherStudy](../Experiments/MEGatherStudy.lean) records the checks in [MEGather](Data/MEGather.csv). Reproduce with `lake exe BrotliFragmentsStudy MEGather | cmp - Research/Data/MEGather.csv`.
