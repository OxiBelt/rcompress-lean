# A vector result with sharp private-gather bounds

[VectorWords](../RCompress/Formats/Brotli/Segmentation/VectorWords.lean) constructs one output position per input byte. The default byte in the executable option projection is unreachable at live positions. Each lane may duplicate the work of its neighbors. A complete four-byte group is processed four times under this design.

The count is a logical read volume, excluding width calculation, boundary generation and cached reuse. The ability to compute output lanes in parallel does not by itself establish a better throughput. This is the control against which a shared-fragment design can be evaluated.

[MDVectorStudy](../Experiments/MDVectorStudy.lean) records the checks in [MDVector](Data/MDVector.csv). Reproduce with `lake exe BrotliLanesStudy MDVector | cmp - Research/Data/MDVector.csv`.
