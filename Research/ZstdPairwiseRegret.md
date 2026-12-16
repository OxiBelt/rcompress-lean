# An independent quadratic oracle on prefix outcomes

[RiskOracle](../RCompress/Formats/Zstd/Templates/Schedule/Robust/RiskOracle.lean) branches on all allowed actions including unprofitable ones. Each outcome contains only the final state e and total bytes n. For a second outcome (t,m), evaluate max(0,n+D(e,t)−m). Take the maximum over all rivals, then the minimum over the first argument.

This derivation can bypass the efficient algorithm completely. An arbitrary future makes the value difference at most the directed toll. The probe favoring t realizes the comparison with that rival. The two inequalities prove exactness. With K emitted paths, direct evaluation takes K² pair charges and exponential path enumeration in general.

[KROracleStudy](../KROracleStudy.lean) exhausts all words through length five over a four-job alphabet, with three incoming states, in [KROracle](Data/KROracle.csv). Reproduce with `lake exe KROracleStudy | cmp - Research/Data/KROracle.csv`.
