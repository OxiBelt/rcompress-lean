# An exact distance oracle by individual symbol inversion

[ConfigurationOracle](../RCompress/Formats/Brotli/Reference/ConfigurationOracle.lean) scans every nominal symbol of every configuration in a profile. Each symbol determines at most one extra value for a target. Subtract the zero-extra distance and divide by the postfix scale. Recheck legality and the full resolution equation to reject nonintegral offsets, out-of-range values and inactive symbols. Zero-width fields force extra zero.

The completeness proof uses the affine resolution identity. The oracle never calls the band selector. [LUOracleStudy](../LUOracleStudy.lean) adds the minimum header cost of each profile and compares the entire candidate set to the proposed choice in [LUOracle](Data/LUOracle.csv). The procedure is bounded by the sum of alphabet sizes per distance, independently of the magnitude of the largest extra value. Reproduce with `lake exe LUOracleStudy | cmp - Research/Data/LUOracle.csv`.
