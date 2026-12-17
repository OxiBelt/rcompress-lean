# From exact masks to subset rewards

[PartialCoverage](../RCompress/Formats/Brotli/Snapshots/Order/PartialCoverage.lean) starts with one mask per page. A prefix earns credit if it covers every distinct ordinal used on the page. Directly walking the pages for each prefix repeats nearly the same tests. A frequency table indexed by exact requirements can be converted to a coverage table one bit at a time.

This is an application of the classical Yates subset transform. See [Björklund et al., section 2.1](https://arxiv.org/pdf/0802.2834) and the independent [Cslib Frontier formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/BooleanAnalysis/SubsetZeta.html). For the wider integer packing context see [Lemire and Boytsov](https://arxiv.org/abs/1209.2137). The implementation here derives the relation directly on natural-number masks and targets the page and order pipeline. The prior formalization is background only.

For a required mask x and chosen mask m, keep x AND m = x and x shifted right by k equal to m shifted right by k. At zero this is equality. At n it is inclusion for n-bit inputs. With bit k set in m, a newly admitted requirement either has the bit and already fits m, or lacks it and fits the mask with that bit cleared. Testing the bit before toggling matters. Toggling a clear bit reverses the direction of inclusion.

[MOCubeStudy](../Experiments/MOCubeStudy.lean) checks the Boolean relation against a coordinate loop and the observed sizes against 3^k times 2^(n−k). The latter identity is a finite check in [MOCube](Data/MOCube.csv). Reproduce with `lake exe ZetaLayersStudy MOCube | cmp - Research/Data/MOCube.csv`.
