# An infinite continuation test reduces to 242 real chunks

[RegretFormula](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RegretFormula.lean) compares two encoders. The first commits its prefix, then optimizes the future from its actual exit. The other knows the prefix and the entire future before deciding. Regret is the first total minus the second. Chunk boundaries and the available action grammar stay fixed.

Necessity follows by appending the empty-target probe and the probe of each other exit. For sufficiency, split an omniscient optimum where the commitment ends. If its exit is e, only the immediate price difference matters. If its exit is t, the continuation can benefit by at most D(e,t). The bound on a rival ending at t then cancels the table credit, leaving exactly the stated inequality.

This covers any length of future. It assumes deterministic irrevocable decisions and an exact future optimizer after the one cut. Later results handle repeated cuts. [KRRiskStudy](../KRRiskStudy.lean) records sampled suffix costs and the exhaustive one-block bound in [KRRisk](Data/KRRisk.csv). Reproduce with `lake exe KRRiskStudy | cmp - Research/Data/KRRisk.csv`.
