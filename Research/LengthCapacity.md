# Exact successful capacity with no length side channel

[SuccessCapacity](../RCompress/Algorithms/Checkpoint/Variable/SuccessCapacity.lean) injects canonical representatives of every integer into an arbitrary faithful encoding. If two labels coincide, paired observations coincide. Their canonical ranks must then coincide as well. The direct rank witnesses sufficiency. The proof tolerates alternative layouts and noncanonical implementations as long as they preserve the required information.

[NGLowerStudy](../Experiments/NGLowerStudy.lean) illustrates the failure of a particular smaller scheme by taking ranks modulo one less than the capacity in [NGLower](Data/NGLower.csv). The universal lower bound is a theorem. The two-endpoint test alone would only reject that specific folding strategy. Reproduce with `lake exe VariableSuccessStudy NGLower | cmp - Research/Data/NGLower.csv`.
