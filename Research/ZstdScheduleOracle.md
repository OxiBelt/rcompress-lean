# An exact enumerator independent of pruning

[ScheduleOracle](../RCompress/Formats/Zstd/Templates/Schedule/ScheduleOracle.lean) recurses on the whole suffix after either retaining the initial state or taking any permitted origin. Unlike the optimized generator, this includes non-improving actions and pays the actual installation cost for each first action. Its membership theorem is against the independent path grammar.

The oracle intentionally takes product-size work in the number of available decisions. Keep it to small horizons for exhaustive experiments. The general theorem uses induction rather than assuming a sampled equality extends beyond the tested cases.

[KQOracleStudy](../KQOracleStudy.lean) runs through every word of length zero through five over four job types in [KQOracle](Data/KQOracle.csv). Reproduce with `lake exe KQOracleStudy | cmp - Research/Data/KQOracle.csv`.
