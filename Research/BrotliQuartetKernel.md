# Fixed-depth sorting for kernel replay

[BoundedCertificate](../RCompress/Formats/Brotli/Segmentation/BoundedCertificate.lean) uses structural recursion on the remaining merge allowance and on tree height. Splitting at the midpoint gives both children at most half the parent capacity. Summing the allowed merged lengths over one level gives at most the input length. Thus the comparison allowance for n entries is at most n times the chosen height. The CSV states this allowance. It excludes elapsed time and does not measure the actual number of comparisons.

This was a proof-engineering bottleneck. A direct duplicate-removal census reached 5,017,104 KiB of local peak resident memory in a trial. Direct kernel reduction through the standard sort also stalled on a small test. A bounded sort let the combined check run with a recorded peak of 2,626,752 KiB. These local observations depend on declaration grouping and the Lean toolchain. They say nothing about decoder speed.

[MFKernelStudy](../Experiments/MFKernelStudy.lean) checks zero, half-full and upper-bound sizes at each height through ten. The edge values in [MFKernel](Data/MFKernel.csv) help catch a sort accidentally returning an empty list at the fuel boundary. The mathematical specification remains the ordinary merge sort. Reproduce with `lake exe BrotliTilesStudy MFKernel | cmp - Research/Data/MFKernel.csv`.
