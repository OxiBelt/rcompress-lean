# Kernel-check the paired population sequence

[DigitPopulation](../RCompress/Formats/Brotli/Segmentation/DigitPopulation.lean) performs exact finite computation with kernel reduction. The search recurrence, bitset updates and packed count have separate semantic proofs. Larger elaboration and numeral limits apply locally to the finite certificate. There is no native evaluation axiom.

An earlier attempt computed each count by recursive subdivision and had a malformed documentation comment in its trial file. That failed process reached 4,917,000 KiB peak resident memory. With the comment fixed and packed counts, the checked trial reached 939,292 KiB under the same local Lean toolchain. These are observations of different proof-checking runs, with no attribution of the whole difference to one change and no native codec performance implication.

[MCMaskStudy](../Experiments/MCMaskStudy.lean) reproduces the numerical sequence in [MCMask](Data/MCMask.csv). The shortCodes column counts unused fixed-width bit patterns. Reproduce with `lake exe BrotliPhasesStudy MCMask | cmp - Research/Data/MCMask.csv`.
