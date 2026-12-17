# Select one digit in every possible state simultaneously

[PeriodicBitplanes](../RCompress/Formats/Brotli/Segmentation/PeriodicBitplanes.lean) uses contiguous triples of radix-three positions at strides 1, 3 and 9, followed by radix-four positions at 27, 108, 432 and 1728. The mask repeats s ones and s·(d−1) zeros. Its coefficient span divides the operating domain at all seven coordinates.

The input to a pass is a characteristic set of table codes. Bit position i represents the state with code i. This is an optimization for discovery and certificate generation. It need not be the memory layout of the final decoder.

[MCStripeStudy](../Experiments/MCStripeStudy.lean) records the checks in [MCStripe](Data/MCStripe.csv). Reproduce with `lake exe BrotliJointStudy MCStripe | cmp - Research/Data/MCStripe.csv`.
