# Refinement for any lossless score format

[CompactInvariant](../RCompress/Formats/Brotli/Snapshots/Order/CompactInvariant.lean) first proves score agreement by strong induction on the numerical mask. Every needed predecessor is smaller, so its round trip makes score-only selection agree with the complete representation. Reading the top entry and tracing the stored heads now gives exactly the reference solution.

The contract is checked at every reachable subproblem. A correct root score in a small demonstration would not justify truncating the inner values. The negative experiment distinguishes reporting an incorrect score from returning a genuinely worse order by independently rescoring that witness.

[MMVerifyStudy](../Experiments/MMVerifyStudy.lean) tests swapped coordinates and the deliberate four-bit truncation against 32 reward patterns per alphabet size. The failures in [MMVerify](Data/MMVerify.csv) are evidence against unrestricted narrowing. Reproduce with `lake exe OrderLinksStudy MMVerify | cmp - Research/Data/MMVerify.csv`.
