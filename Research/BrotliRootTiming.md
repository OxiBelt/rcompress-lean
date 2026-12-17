# Early and late gathering of page masks

[MaskDecisions](../RCompress/Formats/Brotli/Snapshots/Order/MaskDecisions.lean) computes the same relaxed coordinate floor on the explicit mask list or through range queries. Early gathering can avoid second range requests. Late gathering can avoid keeping any per-page records for a rejected period. Neither schedule can substitute an estimated price for the true winning offer.

The result includes the event itself. There is no change to the solver trace, and a rejection at exact equality retains the earlier incumbent. The two versions are suitable for pricing speculation without conflating different search languages.

[MTGuardStudy](../Experiments/MTGuardStudy.lean) compares both variants with the original filter at prices near the lower bound and at the unpaged price in [MTGuard](Data/MTGuard.csv). Reproduce with `lake exe RootLoopStudy MTGuard | cmp - Research/Data/MTGuard.csv`.
